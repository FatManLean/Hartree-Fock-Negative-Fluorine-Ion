#!/bin/bash
# copy all sources, replacing the full library by the reduced one
cd /home/claude/lf; S=/home/claude/hartree-fock-negative-fluorine-ion/src
sed 's/^import Mathlib$/import HFM/' $S/S.lean > OMAStatements/S_hartree_fock_binds_a_negative_atomic_ion.lean
sed 's/^import Mathlib$/import HFM/' $S/R1.lean > OMAReductions/R_hartree_fock_binds_a_negative_atomic_ion_R1.lean
for f in /home/claude/hartree-fock-negative-fluorine-ion/wip/X_*.lean /home/claude/h3parts/*.lean; do b=$(basename $f); sed 's/^import Mathlib$/import HFM/' $f > /tmp/_sf; cmp -s /tmp/_sf $b || cp /tmp/_sf $b; done
