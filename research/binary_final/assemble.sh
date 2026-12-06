#!/bin/bash
# Builds Compose.lean = BinaryFinal.lean + Obligations.lean (imports stripped) + ComposePart.lean
cd "$(dirname "$0")"
{ cat BinaryFinal.lean; grep -v '^import ' Obligations.lean; cat ComposePart.lean; } > Compose.lean
