#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR MIT
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
rm -rf .lake && time lake build
