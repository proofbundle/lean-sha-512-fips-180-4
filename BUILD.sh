#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
rm -rf .lake && time lake build
