#!/bin/bash
# Builds Compose.lean = BinaryFinal.lean + Obligations.lean (imports stripped) + ComposePart.lean
#   + PartitionPart.lean
cd "$(dirname "$0")"
{ cat BinaryFinal.lean; grep -v '^import ' Obligations.lean; cat ComposePart.lean PartitionPart.lean; } > Compose.lean
# Builds DesignLCheck.lean = Obligations.lean + DesignL.lean (imports stripped)
{ cat Obligations.lean; grep -v '^import ' DesignL.lean; } > DesignLCheck.lean
# Builds DesignLFinal.lean = Compose.lean + DesignL.lean (Obligations defs already in Compose)
#   + CoverPart.lean (Cover.lean of exp/binary-cover 3dfbf2f minus its copied-defs sections)
#   + DemandPart.lean (Demand.lean of exp/binary-residues 62be555, own namespace BinaryDemand)
#   + FinalPart.lean
{ cat Compose.lean; grep -v '^import ' DesignL.lean; grep -v '^import ' CoverPart.lean; cat DemandPart.lean; cat FinalPart.lean; } > DesignLFinal.lean
