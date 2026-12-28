#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
for source in Audit.lean Audit/Power.lean Audit/Peak.lean Audit/PeakCode.lean \
  Audit/PairDecision.lean Audit/PairCode.lean Audit/TotalDecision.lean \
  Audit/Standalone.lean Audit/TotalCode.lean Audit/RecurFinal.lean \
  Audit/WatchFinal.lean Audit/PhaseFinal.lean Audit/ForkFinal.lean \
  Audit/ShearFinal.lean Audit/FlagFinal.lean Audit/FedFinal.lean \
  Audit/LoopFinal.lean Audit/Defect.lean Audit/ClockFinal.lean \
  Audit/PublicResults.lean Audit/Obstructions.lean KeyResults.lean \
  Audit/Integral.lean Audit/PSPACE.lean Audit/StableTracking.lean \
  Audit/VirtualRange.lean Audit/ProtectedSupply.lean \
  Audit/ThreadIntegration.lean Audit/PhaseRealization.lean \
  Audit/BoundaryAndTop.lean Audit/RelativeTraversal.lean \
  Audit/MarkerGauge.lean Audit/CommonJets.lean Audit/FixedCore.lean \
  Audit/ConcreteScale.lean Audit/ExactTracking.lean \
  Audit/PerronComparison.lean Audit/ActiveFamily.lean Audit/RankFree.lean \
  Audit/SeedScaled.lean Audit/CommonPrepared.lean Audit/PaidTrace.lean \
  Audit/UniformActual.lean Audit/RotorCalibration.lean \
  Audit/FirstConjugacy.lean Audit/Slow.lean
do
  lake env lean -DwarningAsError=true "$source"
done
