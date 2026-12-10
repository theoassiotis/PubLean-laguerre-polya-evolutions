#!/usr/bin/env bash
# Run from a dedicated checkout with its own Lake dependency checkouts and artifacts.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
lean_home=${LEAN_HOME:-$(lean --print-prefix)}
lean_home=$(cd -- "$lean_home" && pwd -P)
image=${COMPARATOR_IMAGE:-laguerre-polya-check:lean435}
output=${1:-$(mktemp -d)}
mkdir -p -- "$output"
output=$(cd -- "$output" && pwd -P)
max_seconds=${COMPARATOR_TIMEOUT_SECONDS:-1800}
cores=${COMPARATOR_CPUS:-2}
[[ $cores =~ ^[1-9][0-9]*$ && $max_seconds =~ ^[1-9][0-9]*$ ]]
mkdir -p -- "$root/.lake/packages"
[[ ! -L $root/.lake && ! -L $root/.lake/packages ]]
test "$(id -u)" -ne 0

# Match the toolchain before starting a container and make sure the project is
# isolated and offline. Never bind the VM's home, Docker socket or Git credentials.
version=$("$lean_home/bin/lean" --version)
printf '%s\n' "$version" >"$output/toolchain.txt"
if [[ $(<"$root/lean-toolchain") != leanprover/lean4:v4.35.0 ||
      "$version" != *"version 4.35.0,"* ]]; then
  printf 'This verification setup is pinned to Lean v4.35.0.\n' >&2
  exit 2
fi
test -x "$lean_home/bin/nanoda_bin"
docker image inspect "$image" --format '{{.Id}}' >"$output/image.txt"
cpu_list=$(python3 - "$cores" <<'PY'
import os
import sys
print(','.join(map(str, sorted(os.sched_getaffinity(0))[:int(sys.argv[1])])))
PY
)
{
  printf 'source_inventory_sha256=%s\n' "$(sha256sum "$root/verification/files.sha256" | cut -d" " -f1)"
  printf 'host_arch=%s\n' "$(uname -m)"
  printf 'container_cpus=%s\n' "$cpu_list"
  printf 'timeout_seconds=%s\n' "$max_seconds"
} >"$output/run.txt"
(cd "$root" && sha256sum verification/files.sha256) >"$output/inputs.sha256"

sandbox=(--rm --network none --user "$(id -u):$(id -g)"
  --cap-drop ALL --security-opt no-new-privileges --security-opt seccomp=unconfined
  --security-opt systempaths=unconfined --read-only
  --tmpfs /run/user:rw,noexec,nosuid,nodev,mode=0755
  --tmpfs /tmp:rw,exec,nosuid,nodev,mode=1777,size=2g
  --pids-limit 384 --cpuset-cpus "$cpu_list"
  --mount "type=bind,source=$root,target=/project,readonly"
  --mount "type=bind,source=$root/.lake,target=/project/.lake"
  --mount "type=bind,source=$lean_home,target=/opt/lean,readonly"
  --env HOME=/tmp --env PATH=/opt/lean/bin:/usr/local/bin:/usr/bin:/bin
  --workdir /project)
sandbox+=("$image")

printf 'check\texit\tseconds\n' >"$output/status.tsv"
failed=0
run() {
  local label=$1 start=$SECONDS status=0 cidfile
  shift
  printf 'Running %s\n' "$label"
  cidfile=$(mktemp -d "$output/.container.XXXXXX")/id
  timeout --kill-after=15s "$max_seconds" docker run --cidfile "$cidfile" "${sandbox[@]}" "$@" \
    >"$output/$label.log" 2>&1 || status=$?
  if [[ -s $cidfile ]]; then
    docker rm -f "$(<"$cidfile")" >/dev/null 2>&1 || true
    rm -- "$cidfile"
  fi
  rmdir -- "${cidfile%/*}"
  printf '%s\t%s\t%s\n' "$label" "$status" "$((SECONDS - start))" >>"$output/status.tsv"
  if ((status != 0)); then
    failed=1
    tail -n 20 "$output/$label.log" >&2
  fi
  return "$status"
}

run source-snapshot python3 verification/check.py
run sandbox bwrap --ro-bind / / --unshare-all --die-with-parent -- /bin/true
run container-tools dpkg-query -W bubblewrap git python3-minimal
run build lake build || true
if run comparator lake comparator --config comparators/main.json; then
  run axioms lake env lean -DautoImplicit=false -DwarningAsError=true comparators/ComparatorChecks/Axioms.lean || true
fi
run comparator-nanoda lake comparator --config comparators/main-nanoda.json || true
run kernel-replay lake env leanchecker LaguerrePolyaEvolutions.MainTheorems || true

printf 'Verification logs in %s\n' "$output"
exit "$failed"
