#!/bin/sh
# Default verification; no solver runs or benchmark computations.
set -eu
cd "$(dirname "$0")"
lake build
for source in Audit.lean Audit/PublicResults.lean Audit/Obstructions.lean KeyResults.lean Audit/Integral.lean Audit/PSPACE.lean Audit/StableTracking.lean
do
  lake env lean -DwarningAsError=true "$source"
done
