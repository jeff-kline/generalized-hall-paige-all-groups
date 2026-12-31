#!/bin/sh
set -eu
umask 077
cd "$(dirname "$0")"
[ "$#" = 0 ] || exit 2
ruby inputs.rb fetch
