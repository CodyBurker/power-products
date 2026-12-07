#!/bin/bash
# Builds Compose.lean = BinaryFinal.lean + Obligations.lean (imports stripped) + ComposePart.lean
#   + PartitionPart.lean
cd "$(dirname "$0")"
{ cat BinaryFinal.lean; grep -v '^import ' Obligations.lean; cat ComposePart.lean PartitionPart.lean; } > Compose.lean
# Builds DesignLCheck.lean = Obligations.lean + DesignL.lean (imports stripped)
{ cat Obligations.lean; grep -v '^import ' DesignL.lean; } > DesignLCheck.lean
