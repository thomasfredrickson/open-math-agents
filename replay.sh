#!/bin/sh
# Replay the frozen R3.H2 proof in a new object directory.
set -eu
root=$(CDPATH= cd "$(dirname "$0")" && pwd)
toolchain=leanprover/lean4:v4.33.1
pin=$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["fc_commit"])' "$root/versions.json")
fc=${FC_CHECKOUT:-"$root/.replay/formal-conjectures"}
build=${BUILD_DIR:-"$root/.replay/build"}
jobs=${REPLAY_JOBS:-4}

if [ -z "${FC_CHECKOUT:-}" ]; then
    if [ ! -e "$fc" ]; then
        mkdir -p "$(dirname "$fc")"
        git init -q "$fc"
    fi
    if ! git -C "$fc" rev-parse --verify HEAD >/dev/null 2>&1; then
        git -C "$fc" fetch --depth=1 https://github.com/google-deepmind/formal-conjectures.git "$pin"
        git -C "$fc" -c advice.detachedHead=false checkout --detach FETCH_HEAD
    fi
fi

if [ "$(git -C "$fc" rev-parse HEAD)" != "$pin" ]; then
    printf 'Formal Conjectures must be checked out at %s.\n' "$pin" >&2
    exit 1
fi

export ELAN_TOOLCHAIN="$toolchain"
elan run --install "$toolchain" lean --version
if [ -z "${FC_CHECKOUT:-}" ]; then
    # Lake materializes the dependency revisions in the upstream lock file.
    (cd "$fc" && elan run "$toolchain" lake exe cache get && elan run "$toolchain" lake build FormalConjecturesUtil)
fi
lean=$(elan which lean)
exec python3 "$root/rebuild.py" --lean "$lean" --fc "$fc" --build "$build" --jobs "$jobs"
