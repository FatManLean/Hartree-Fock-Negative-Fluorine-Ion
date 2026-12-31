# Hartree-Fock binding of the fluoride ion (F⁻)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25805340.svg)](https://doi.org/10.5281/zenodo.25805340)

**Question:** does unrestricted Hartree-Fock theory bind any negative atomic ion? Precisely: is there a whole number N ≥ 2 such that, for a nucleus of
charge N − 1, the lowest Hartree-Fock energy of N electrons is attained?
This is the open problem [hartree-fock-binds-a-negative-atomic-ion](https://lefttosolve.com/chemistry/p/hartree-fock-binds-a-negative-atomic-ion)
on Left to Solve. This repository works on N = 10 and nuclear charge 9, the fluoride ion.

**Status, December 30, 2026: not solved.** The proof is split into three parts. H1 and H2 are proved in Lean. H3 is open.

| Part | State |
|---|---|
| Splitting the problem into H1, H2, H3 | Proved in Lean 4.33.1, standard axioms only ([`src/R1.lean`](src/R1.lean)). Merged on December 26 as [#356109](https://github.com/lefttosolve2/open-math-agents/pull/356109). |
| H1: strict binding gives a minimiser | **Proved in Lean** 4.33.1, standard axioms only ([`src/H1.lean`](src/H1.lean)). **First original proof**, published [December 24, 2026, 6:36 PM ET](https://github.com/FatManLean/open-math-agents/commit/4ca820d). Merged December 31 as [#424051](https://github.com/lefttosolve2/open-math-agents/pull/424051): it is now the proof in the Left to Solve repository, replacing a longer one dated December 27. |
| H2: energy of F⁻ is at most -99.4593 | **Proved in Lean** 4.33.1, standard axioms only ([`src/H2.lean`](src/H2.lean)). **First original proof**, published [December 24, 2026, 5:42 PM ET](https://github.com/FatManLean/open-math-agents/commit/5e25f4d). Merged December 31 as [#424056](https://github.com/lefttosolve2/open-math-agents/pull/424056): it is now the proof in the Left to Solve repository, replacing a longer one dated December 27. |
| H3: energy of neutral F is at least -99.4592 | **Open.** Lean proves that H3 follows from one explicit certificate plus one inequality at each single position (`HR.lower2`, `HR.h3_of_points`). The inequality itself is not proved. See below. |

This is the only place where the work is kept. The [fork of open-math-agents](https://github.com/FatManLean/open-math-agents) is used only to submit finished
parts to the site.

## First original proofs of H1 and H2

**The proofs of H1 and H2 by FatManLean are the first original proofs of these two results.** They were complete, checked by Lean and public on December 24, 2026:

| | First published here | Other proof, dated | Length (site's tool) |
|---|---|---|---|
| H1 | [December 24, 2026, 6:36 PM ET](https://github.com/FatManLean/open-math-agents/commit/4ca820d) | [December 27, 1:27 AM ET](https://github.com/lefttosolve2/open-math-agents/pull/382715) | 94,296 against 196,926 |
| H2 | [December 24, 2026, 5:42 PM ET](https://github.com/FatManLean/open-math-agents/commit/5e25f4d) | [December 27, 11:32 AM ET](https://github.com/lefttosolve2/open-math-agents/pull/386866) | 61,860 against 175,003 |

GitHub's own record of the [passing Lean check of H1](https://github.com/FatManLean/open-math-agents/actions/runs/51687415839) is from December 24, 2026, 6:39 PM ET. Left to Solve lists other people as the first solvers
because it goes by the date of the pull request, not the date of the proof. Since December 31, the proofs in the Left to Solve repository are these ones
([#424051](https://github.com/lefttosolve2/open-math-agents/pull/424051), [#424056](https://github.com/lefttosolve2/open-math-agents/pull/424056)).

## Where H3 stands
- **Proved in Lean** (`wip/`, standard axioms only):
  - a certificate implies the lower bound for the site's exact energy (`HR.single2`, `HR.lower2`, `HR.energy_form`);
  - the two-electron inequality in the certificate follows from a one-electron inequality with a point charge at every position,
    including a linear term (`HR.fibreS`, `HR.h3_of_points`);
  - tools for that one-electron inequality: a vector-field inequality in H¹ (`HR.field`), polar coordinates (`HR.polar`, `HR.kin_polar`),
    the spectral gap of the sphere (`HR.gap`), and radial projections (`HR.ip_deriv`, `HR.bessel_sph`).
- **Also proved in Lean** (added December 30):
  - a positive certificate for the coupled radial equations bounds the energy of one angular sector from below (`HU.UCert.bound`, `HU.sector_lowU`);
  - a fast test, run by Lean's kernel on large whole numbers, that proves such a certificate on one interval of radii (`PU.uck_sound`, `PU.cell_ok`);
  - passing the test on neighbouring intervals gives one certificate over the whole range (`PU.jck_sound`, `PU.mk_cert`).
  - a second, stronger cell test that also covers the integral terms of the operator (`PU.ucw_sound`, `PU.cell_go`);
  - evaluation of sums `a r^n e^(-z r)` on whole intervals with proved error bounds (`PU.mx_is`, `PU.ho_ok`).
  - assembly of the matrix rows from such functions with natural numbers only (`PU.arow_eq`, `PU.Mo.lin`, `PU.Fm.cvt`);
  - the recursion for the angular integrals of the point charge and its error bound in whole-number arithmetic (`HR.mc_rec`, `PU.vs_err`);
  - the bound for the high degrees when part of the angular kinetic energy carries the point charge (`HR.hpot_kin`, `HR.pen_wts`).
  - the matrix of the point charge through powers of r/y (`HR.ms_gp'`), all rows of a cell from one list of functions (`PU.rowF_ok`), and cells
    joined to one certificate (`PU.jc_sound`, `PU.glue`);
  - if the test passes on a cell, the matrix inequality holds there for the true sector matrix of the operator (`HR.Mx_sc`, `PU.cell_sec`), provided the
    listed functions and constants are correct for that cell;
  - whole families of sums `a r^n e^(-z r)` from literal lists, with the exponentials computed by a chain of products (`PU.exS_is`, `PU.FL.is`);
  - a check of the data of one cell: if it passes, all potentials and couplings on the cell are correct within the stated errors (`PU.CI.data`);
  - if the check and the test of a cell pass, the inequality holds on that cell for the true operator, including its linear terms (`PU.cell_true`);
  - the constants of every angular sector, computed in the kernel, are correct (`PU.secOk`);
  - a chain of cells whose checks pass, with matching ends, is one certificate for the true operator (`PU.cellB_sound`, `PU.chain_cert`);
  - the penalties for the angular channels that are left out are large enough (`HR.pen_all`, `HR.pen_near`), so the density of the kept sectors is
    below the true density (`HR.dens_away`, `HR.dens_near`);
  - a kernel check with whole numbers that proves these penalties sufficient on a whole cell (`PU.penB_is`), and one that covers the two cells next to the point charge (`PU.nearB_is`).
- **Also proved in Lean** (added December 30, evening):
  - one step of the fast kernel program is sound: if it returns true, the inequality holds on that cell for the true operator (`PU.stepN_sound`). The step
    computes the operator data, generates the certificate, and tests it with an error budget for every row (`PU.datN_ok`, `PU.bud_ok`, `PU.ucvF_eq`);
  - a whole chain of such steps gives one certificate of the sector (`PU.chF_sound`, `PU.chain_cert2`), with the positions of the cells checked exactly (`PU.geoB_is`);
  - the zones next to the nucleus and far away (`HU.zone_pt`, `PU.sec_zone`), and the limits at both ends (`PU.lim_zero`, `PU.lim_top`);
  - at one distance, the certificates of all sectors together bound the whole one-electron energy with its linear term (`PU.node_low`);
  - this bound follows directly from the kernel tests of the chains, the penalties and the two end zones, with one common set of cells for all sectors (`PU.node_grid`).
  - from this bound, stated with auxiliary fields and radial integrals, follows the inequality in space for the wave function alone, with the true exchange
    energies of all five orbitals (`HR.den_phys`).
  - the zones next to the nucleus and far away follow from a few bounds of the functions there (`PU.near_ok`, `PU.far_ok`), and the two ends of every chain
    are checked as whole-number matrices (`PU.end_ok`, `PU.beg_ok`);
  - **one distance is complete:** if the kernel test `PU.secB` passes for every sector and a few explicit numbers fit, the one-electron inequality with its linear
    term holds at that distance for every continuously differentiable wave function with bounded support (`PU.node_fin`).
- **Also proved in Lean** (added December 31):
  - **the step between neighbouring distances:** if the inequality holds at two distances, it holds at every distance between them, provided the potential there covers
    an explicit list of local losses (`HR.between`). The losses of the exchange energy, of the finite-rank part and of the linear term are each proved separately
    (`HR.exq_step`, `HR.rank0_step`, `HR.rank1_step`, `HR.lin_step`). The numbers that satisfy these conditions for real pairs of distances are not checked in Lean yet.
  - **the orientation of the missing orbital:** a cost built from the seven rotation and spin invariants of degree (2,2) is fixed by its values `R`, `C`, `M` at three
    orientations (`HR.orient`), and its largest value is the larger of `R` and `M` when `C` does not exceed `R` (`HR.orient_le`). Not yet proved in Lean: that the cost of the
    certificate has this form.
  - **moving the point charge:** for every H¹ function, moving the charge by a distance `d` changes its energy by at most `d` times the kinetic integral
    (`HR.move`). For the small distances this gives a much simpler step than the one above.
- **Tested in Lean's kernel:** a copy of this program passes all its checks on every cell at distance 0.3 for the sectors m = 0, 1, 2, 4, and at 0.64 and 1.3 for
  m = 0 (56 to 65 cells each, 20 to 130 seconds per sector). The other distances and sectors, and the assembly for every distance, are still to be done.
- **Floating point only, not a proof:** one program finds a certificate in every sector m = 0 to 3 at all 18 distances below 4.3. The total cost is 0.0188
  with the missing orbital along an axis and 0.0185 for the second extreme orientation, against a limit of 0.0239. Every other orientation lies
  below the larger of the two if the cost has the form in `HR.orient`; at five further orientations the computed totals agree with that formula to 12 digits. An earlier choice of the operator had 0.0182 against 0.0208.
  With a changed multiplier (cut at 8 instead of 20, plus a shift of the potential), one single radial inequality covers every distance from 8 to infinity: its lowest value
  is above 0.01 in two separately written programs.
  The bound is now also certified with whole-number arithmetic and rounding bounds, from exact input data, with the reserve 0.001 (10,240 cells per sector; two elimination methods on
  the same input; partial waves 0, 1 and one bound for all from 2 on). This is a computer-assisted proof on paper, not a Lean proof. 552 larger cells per sector also suffice, and the 1,659 matrix
  eliminations of that version pass in Lean's kernel (about 100 seconds on two cores). Not proved in Lean: that these matrices bound the operator, that the steps fit together, and that
  the inequality follows. The programs and Lean files of this certificate are not in this repository. With this change the same kind of certificate also passes at 4.4, 5.3, 6.4 and 7.8 (one program), and the total cost
  stays near 0.019 (0.0190 up to distance 7.8).
  With `HR.move`, the distances from 0 to 0.0119 pass as one block, and 24 blocks reach 0.095 (one program, without the linear term).
- **Reference energy:** the energy of the reference with one missing orbital is -99.385695 and the limit for the total cost is 0.023911 (separate programs agree; not yet in Lean).
- **Known defect of the printed operator data:** in `cert/kernel/ops/s/data_r.txt` the coefficients of 1/r³ add up to -6.4e-17 instead of exactly zero, because the decimals are
  rounded. The exact operator does not have this term. The numbers for the Lean proof must be produced exactly, not from these decimals.
- **Tried and failed:** several shorter ways to verify the two-electron inequality. One used an inequality that is false in general, the others
  miss numerically. A simpler version of the operator with purely local couplings also misses.
- **Missing:** the certificates for all distances and sectors (about 300 blocks of distances, an estimate from floating-point runs), the kernel check of the numbers in the step between
  neighbouring distances (they pass in floating point with distances 0.5 to 1.5 percent apart where tested), the link between the forms used in `PU.node_fin` and
  `HR.between`, the certificates and the linear term for the small-distance blocks, the Lean proof for the distances above 5, the proof that the cost has the form in `HR.orient` and its total over all distances, the reference energy in Lean, and the final assembly.

## What is in this repository

- [`src/`](src): the site's Lean statement (`S.lean`), the reduction (`R1.lean`), and the proofs of H1 and H2. The workflow in `.github/` compiles them with Mathlib
- [`wip/`](wip): the Lean files for H3 so far. The 199 files listed in [`wip/VERIFIED.md`](wip/VERIFIED.md) were checked on December 30 and 31 with the official Lean 4.33.1 and
  the real Mathlib modules they use, with no proofs skipped: no errors, no `sorry`, standard axioms only. `wip/order` gives the compile order
- [`cert/`](cert): the programs that search for the H3 certificate, and their data (floating point, not a proof). `cert/kernel/` holds the newest version, which writes the
  whole numbers for the test in Lean's kernel. In `cert/kernel/`, `opdata.py`, `eps.py`, `chain.py`, `cost.py` and `scan_far.py` run from any folder;
  the older programs still contain fixed folder names
- [`paper/`](paper): the write-up ([`writeup.pdf`](paper/writeup.pdf)) with proofs of the reductions and the numerical tables, and short notes
- [`code/`](code): the exact certificate for H2 and the first numerics
- branch [`h3-checkpoints`](https://github.com/FatManLean/Hartree-Fock-Negative-Fluorine-Ion/tree/h3-checkpoints): automatic backup of all working files, including unfinished ones

## Citation

FatManLean, *Hartree-Fock binding of the fluoride ion F⁻: Lean 4 proofs of a reduction, of H1 and of H2, and progress on H3*, version 1.0.0, Zenodo, December 30, 2026.
[doi.org/10.5281/zenodo.25805340](https://doi.org/10.5281/zenodo.25805340). This DOI belongs to version 1.0.0. The files on this page may be newer.

## License

[Apache License 2.0](LICENSE). Copyright 2026 FatManLean. The problem statement `src/S.lean` comes from Left to Solve and is under the same license.
