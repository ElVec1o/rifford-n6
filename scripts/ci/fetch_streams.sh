#!/bin/bash
# Download stream archives (release assets of tag $STREAMS_TAG, default streams-v1) and check them:
# archive SHA-256 against data/STREAMS_ARCHIVES.sha256, every member against data/STREAMS.sha256.
# usage: fetch_streams.sh U P1 P2a lists   (any subset)  -> streams/<member paths>
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
TAG="${STREAMS_TAG:-streams-v1}"; mkdir -p streams dl
for a in "$@"; do
  f=n6_$a.tar.zst
  [ -f dl/$f ] || gh release download "$TAG" --repo "$GITHUB_REPOSITORY" -p "$f" -D dl
  (cd dl && grep "  $f\$" "$ROOT/data/STREAMS_ARCHIVES.sha256" | sha256sum -c -)
  zstd -dc dl/$f | tar -xf - -C streams
  tar -tf <(zstd -dc dl/$f) | while read -r m; do grep -F "  $m" "$ROOT/data/STREAMS.sha256" | grep -E "  $m\$" ; done > dl/$a.sha
  [ "$(wc -l < dl/$a.sha)" = "$(tar -tf <(zstd -dc dl/$f) | wc -l)" ] || { echo "member missing from STREAMS.sha256"; exit 1; }
  (cd streams && sha256sum -c --quiet "$ROOT/dl/$a.sha")
  echo "streams $a: OK ($(wc -l < dl/$a.sha) files)"
done
