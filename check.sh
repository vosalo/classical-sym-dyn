#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
for source in Audit.lean KeyResults.lean \
  Audit/PublicResults.lean Audit/Obstructions.lean Audit/Integral.lean \
  Audit/PSPACE.lean Audit/StableTracking.lean Audit/VirtualRange.lean \
  Audit/ProtectedSupply.lean
do
  lake env lean -DwarningAsError=true "$source"
done
