module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchApplicationsPlanarDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Query-Length Parameters and Logspace Uniformity Bounds for Planar Matching `TC¹` Circuits

Defines the query-length parameter functions, offsets, polynomial/logarithmic growth bounds, and
linear-space computability (`ComputableInSpace`) witnesses consumed by
`SearchApplicationsPlanarCircuit`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Query-Length Parameters, Offsets, and Polynomial / Log Bounds -/

section PlanarCircuitParams

/-- Half-vertex parameter `m` recovered from query bitstring length `L`. -/
@[expose] def plML (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  strictMonoFloor (planarQLen0 cW isRB) L

theorem plML_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plML cW isRB L = strictMonoFloor (planarQLen0 cW isRB) L := rfl

/-- Parameter/offset helper `plVL` for the planar matching `TC^1` circuit family. -/
@[expose] def plVL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := planarV (plML cW isRB L)

theorem plVL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) : plVL cW isRB L = planarV (plML cW isRB L) := rfl
/-- Parameter/offset helper `plEcapL` for the planar matching `TC^1` circuit family. -/
@[expose] def plEcapL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := planarEcap (plML cW isRB L)

theorem plEcapL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plEcapL cW isRB L = planarEcap (plML cW isRB L) := rfl
/-- Parameter/offset helper `plDkasL` for the planar matching `TC^1` circuit family. -/
@[expose] def plDkasL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := kasD (plEcapL cW isRB L)

theorem plDkasL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plDkasL cW isRB L = kasD (plEcapL cW isRB L) := rfl
/-- Parameter/offset helper `plBInL` for the planar matching `TC^1` circuit family. -/
@[expose] def plBInL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := planarInBits cW (plML cW isRB L)

theorem plBInL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plBInL cW isRB L = planarInBits cW (plML cW isRB L) := rfl
/-- Parameter/offset helper `plBWL` for the planar matching `TC^1` circuit family. -/
@[expose] def plBWL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  srchBFn (plEcapL cW isRB L) (plBInL cW isRB L)

theorem plBWL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plBWL cW isRB L = srchBFn (plEcapL cW isRB L) (plBInL cW isRB L) := rfl
/-- Parameter/offset helper `plBL` for the planar matching `TC^1` circuit family. -/
@[expose] def plBL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := 2 ^ plBWL cW isRB L

theorem plBL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) : plBL cW isRB L = 2 ^ plBWL cW isRB L := rfl
/-- Parameter/offset helper `plMultL` for the planar matching `TC^1` circuit family. -/
@[expose] def plMultL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  if isRB then plML cW isRB L + 1 else 1

theorem plMultL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plMultL cW isRB L = if isRB then plML cW isRB L + 1 else 1 := rfl
/-- Parameter/offset helper `plMBL` for the planar matching `TC^1` circuit family. -/
@[expose] def plMBL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := plMultL cW isRB L * plBL cW isRB L

theorem plMBL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plMBL cW isRB L = plMultL cW isRB L * plBL cW isRB L := rfl
/-- Parameter/offset helper `plDdegL` for the planar matching `TC^1` circuit family. -/
@[expose] def plDdegL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := plMBL cW isRB L - 1

theorem plDdegL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) : plDdegL cW isRB L = plMBL cW isRB L - 1 := rfl
/-- Parameter/offset helper `plPmaxL` for the planar matching `TC^1` circuit family. -/
@[expose] def plPmaxL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  planarPrimeBound (plML cW isRB L) (plDdegL cW isRB L)

theorem plPmaxL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plPmaxL cW isRB L = planarPrimeBound (plML cW isRB L) (plDdegL cW isRB L) := rfl
/-- Parameter/offset helper `plP2L` for the planar matching `TC^1` circuit family. -/
@[expose] def plP2L (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := max (plPmaxL cW isRB L) 2

theorem plP2L_eq (cW : ℕ) (isRB : Bool) (L : ℕ) : plP2L cW isRB L = max (plPmaxL cW isRB L) 2 := rfl
/-- Parameter/offset helper `plLreachL` for the planar matching `TC^1` circuit family. -/
@[expose] def plLreachL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  Nat.log2 (plVL cW isRB L + 1) + 1

theorem plLreachL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plLreachL cW isRB L = Nat.log2 (plVL cW isRB L + 1) + 1 := rfl
/-- Parameter/offset helper `plNInstL` for the planar matching `TC^1` circuit family. -/
@[expose] def plNInstL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  planarGenInstLen cW isRB (plML cW isRB L)

theorem plNInstL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plNInstL cW isRB L = planarGenInstLen cW isRB (plML cW isRB L) := rfl
/-- Parameter/offset helper `plOffRedL` for the planar matching `TC^1` circuit family. -/
@[expose] def plOffRedL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  planarInstLen cW (plML cW isRB L)

theorem plOffRedL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOffRedL cW isRB L = planarInstLen cW (plML cW isRB L) := rfl
/-- Parameter/offset helper `plOffTL` for the planar matching `TC^1` circuit family. -/
@[expose] def plOffTL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plNInstL cW isRB L + plEcapL cW isRB L * plBWL cW isRB L

theorem plOffTL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOffTL cW isRB L = plNInstL cW isRB L + plEcapL cW isRB L * plBWL cW isRB L := rfl
/-- Parameter/offset helper `plCarry6L` for the planar matching `TC^1` circuit family. -/
@[expose] def plCarry6L (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plBL cW isRB L + plMultL cW isRB L + 1

theorem plCarry6L_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plCarry6L cW isRB L = plBL cW isRB L + plMultL cW isRB L + 1 := rfl
/-- Parameter/offset helper `plCopyWL` for the planar matching `TC^1` circuit family. -/
@[expose] def plCopyWL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  parSqrtCopyW (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L)

theorem plCopyWL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plCopyWL cW isRB L =
      parSqrtCopyW (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L) := rfl
/-- Parameter/offset helper `plPSWL` for the planar matching `TC^1` circuit family. -/
@[expose] def plPSWL (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  parSqrtWidth (plCarry6L cW isRB L) (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L)

theorem plPSWL_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plPSWL cW isRB L =
      parSqrtWidth (plCarry6L cW isRB L) (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L) :=
        rfl

/-- Parameter/offset helper `plKasEnd` for the planar matching `TC^1` circuit family. -/
@[expose] def plKasEnd (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := L + kasWidth (plEcapL cW isRB L)

theorem plKasEnd_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plKasEnd cW isRB L = L + kasWidth (plEcapL cW isRB L) := rfl
/-- Planar matching `TC^1` stage `S3a` end wire offset. -/
@[expose] def plS3aEnd (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  L + plEcapL cW isRB L + plEcapL cW isRB L * plVL cW isRB L * plVL cW isRB L

theorem plS3aEnd_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plS3aEnd cW isRB L =
      L + plEcapL cW isRB L + plEcapL cW isRB L * plVL cW isRB L * plVL cW isRB L := rfl
/-- Planar matching `TC^1` stage `S3b` end wire offset. -/
@[expose] def plS3bEnd (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  L + plEcapL cW isRB L + boolImmWidth (plVL cW isRB L) (plLreachL cW isRB L)

theorem plS3bEnd_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plS3bEnd cW isRB L =
      L + plEcapL cW isRB L + boolImmWidth (plVL cW isRB L) (plLreachL cW isRB L) := rfl
/-- Parameter/offset helper `plOff5Ge` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5Ge (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := 2 * (L + plEcapL cW isRB L)

theorem plOff5Ge_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5Ge cW isRB L = 2 * (L + plEcapL cW isRB L) := rfl
/-- Parameter/offset helper `plOff5Le` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5Le (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5Ge cW isRB L + plVL cW isRB L * (plML cW isRB L + 1)

theorem plOff5Le_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5Le cW isRB L = plOff5Ge cW isRB L + plVL cW isRB L * (plML cW isRB L + 1) := rfl
/-- Planar matching `TC^1` stage `S5a` end wire offset. -/
@[expose] def plS5aEnd (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5Le cW isRB L + plVL cW isRB L * (plML cW isRB L + 1)

theorem plS5aEnd_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plS5aEnd cW isRB L = plOff5Le cW isRB L + plVL cW isRB L * (plML cW isRB L + 1) := rfl
/-- Parameter/offset helper `plOff5bT` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5bT (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plEcapL cW isRB L * plMBL cW isRB L

theorem plOff5bT_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5bT cW isRB L = plEcapL cW isRB L * plMBL cW isRB L := rfl
/-- Parameter/offset helper `plOff5bK` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5bK (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5bT cW isRB L + plBL cW isRB L

theorem plOff5bK_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5bK cW isRB L = plOff5bT cW isRB L + plBL cW isRB L := rfl
/-- Parameter/offset helper `plOff5bE0` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5bE0 (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5bK cW isRB L + plMultL cW isRB L

theorem plOff5bE0_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5bE0 cW isRB L = plOff5bK cW isRB L + plMultL cW isRB L := rfl
/-- Parameter/offset helper `plOff5bE1` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5bE1 (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5bE0 cW isRB L + plEcapL cW isRB L * plVL cW isRB L

theorem plOff5bE1_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5bE1 cW isRB L = plOff5bE0 cW isRB L + plEcapL cW isRB L * plVL cW isRB L := rfl
/-- Parameter/offset helper `plOff5bOriP` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5bOriP (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5bE1 cW isRB L + plEcapL cW isRB L * plVL cW isRB L

theorem plOff5bOriP_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5bOriP cW isRB L = plOff5bE1 cW isRB L + plEcapL cW isRB L * plVL cW isRB L := rfl
/-- Parameter/offset helper `plOff5bOriN` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5bOriN (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5bOriP cW isRB L + plEcapL cW isRB L

theorem plOff5bOriN_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5bOriN cW isRB L = plOff5bOriP cW isRB L + plEcapL cW isRB L := rfl
/-- Parameter/offset helper `plOff5bSz` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5bSz (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5bOriN cW isRB L + plEcapL cW isRB L

theorem plOff5bSz_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5bSz cW isRB L = plOff5bOriN cW isRB L + plEcapL cW isRB L := rfl
/-- Planar matching `TC^1` stage `S5b` end wire offset. -/
@[expose] def plS5bEnd (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5bSz cW isRB L + plVL cW isRB L * (plML cW isRB L + 1)

theorem plS5bEnd_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plS5bEnd cW isRB L = plOff5bSz cW isRB L + plVL cW isRB L * (plML cW isRB L + 1) := rfl
/-- Parameter/offset helper `plOff5cK` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5cK (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ := plBL cW isRB L

theorem plOff5cK_eq (cW : ℕ) (isRB : Bool) (L : ℕ) : plOff5cK cW isRB L = plBL cW isRB L := rfl
/-- Parameter/offset helper `plOff5cEven` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5cEven (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5cK cW isRB L + plMultL cW isRB L

theorem plOff5cEven_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5cEven cW isRB L = plOff5cK cW isRB L + plMultL cW isRB L := rfl
/-- Parameter/offset helper `plOff5cP0` for the planar matching `TC^1` circuit family. -/
@[expose] def plOff5cP0 (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5cEven cW isRB L + plVL cW isRB L

theorem plOff5cP0_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plOff5cP0 cW isRB L = plOff5cEven cW isRB L + plVL cW isRB L := rfl
/-- Parameter/offset helper `plBlk5c` for the planar matching `TC^1` circuit family. -/
@[expose] def plBlk5c (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plEcapL cW isRB L * plVL cW isRB L * plVL cW isRB L * plMBL cW isRB L

theorem plBlk5c_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plBlk5c cW isRB L = plEcapL cW isRB L * plVL cW isRB L * plVL cW isRB L * plMBL cW isRB L := rfl
/-- Planar matching `TC^1` stage `S5c` end wire offset. -/
@[expose] def plS5cEnd (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  plOff5cP0 cW isRB L + 4 * plBlk5c cW isRB L

theorem plS5cEnd_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plS5cEnd cW isRB L = plOff5cP0 cW isRB L + 4 * plBlk5c cW isRB L := rfl
/-- Planar matching `TC^1` stage `S8` end wire offset. -/
@[expose] def plS8End (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  (plPmaxL cW isRB L + 1) * plMBL cW isRB L

theorem plS8End_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plS8End cW isRB L = (plPmaxL cW isRB L + 1) * plMBL cW isRB L := rfl

/-- Uniform wire width across all stages of `planarCircuitUniform cW isRB`. -/
@[expose] def plWtot (cW : ℕ) (isRB : Bool) (L : ℕ) : ℕ :=
  max (max (plKasEnd cW isRB L) (plS3aEnd cW isRB L))
    (max (max (plS3bEnd cW isRB L) (plS5aEnd cW isRB L))
      (max (max (plS5bEnd cW isRB L) (plS5cEnd cW isRB L))
        (max (plPSWL cW isRB L) (max (plS8End cW isRB L) 1))))

theorem plWtot_eq (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plWtot cW isRB L =
      max (max (plKasEnd cW isRB L) (plS3aEnd cW isRB L))
        (max (max (plS3bEnd cW isRB L) (plS5aEnd cW isRB L))
          (max (max (plS5bEnd cW isRB L) (plS5cEnd cW isRB L))
            (max (plPSWL cW isRB L) (max (plS8End cW isRB L) 1)))) := rfl

theorem plML_le (cW : ℕ) (isRB : Bool) (L : ℕ) : plML cW isRB L ≤ L :=
  strictMonoFloor_le (planarQLen0_strictMono cW isRB) (planarQLen0_zero cW isRB) L

theorem plBL_pos (cW : ℕ) (isRB : Bool) (L : ℕ) : 0 < plBL cW isRB L := Nat.two_pow_pos _

theorem plMultL_pos (cW : ℕ) (isRB : Bool) (L : ℕ) : 0 < plMultL cW isRB L := by
  unfold plMultL; split_ifs <;> omega

theorem plMBL_pos (cW : ℕ) (isRB : Bool) (L : ℕ) : 0 < plMBL cW isRB L :=
  Nat.mul_pos (plMultL_pos cW isRB L) (plBL_pos cW isRB L)

theorem plDdegL_add_one (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plDdegL cW isRB L + 1 = plMBL cW isRB L := by
  unfold plDdegL; have := plMBL_pos cW isRB L; omega

theorem plBWL_ge_three (cW : ℕ) (isRB : Bool) (L : ℕ) : 3 ≤ plBWL cW isRB L := by
  unfold plBWL; dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega

theorem plWtot_pos (cW : ℕ) (isRB : Bool) (L : ℕ) : 0 < plWtot cW isRB L := by
  unfold plWtot; omega

theorem plCopyWL_pos (cW : ℕ) (isRB : Bool) (L : ℕ) : 0 < plCopyWL cW isRB L := by
  unfold plCopyWL; dsimp only [parSqrtCopyW_eq]; dsimp only [berkDetWidth_eq, berkW2_eq,
    immWidth_eq]; omega

theorem plBWL_le_log2 (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plBWL cW isRB L ≤ (2 * cW + 25) * (Nat.log2 L + 1) := by
  have hm : plML cW isRB L ≤ L := plML_le cW isRB L
  have hL1 : L + 1 ≤ 2 ^ (Nat.log2 L + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have hecap : plEcapL cW isRB L + 1 < 2 ^ (2 * (Nat.log2 L + 1) + 3) := by
    have h1 : plEcapL cW isRB L + 1 ≤ 4 * (L + 1) ^ 2 := by
      unfold plEcapL; dsimp only [planarEcap_eq]; nlinarith
    have h2 : (L + 1) ^ 2 ≤ (2 ^ (Nat.log2 L + 1)) ^ 2 := Nat.pow_le_pow_left hL1 2
    rw [← pow_mul, mul_comm (Nat.log2 L + 1) 2] at h2
    have h3 : 4 * 2 ^ (2 * (Nat.log2 L + 1)) < 2 ^ (2 * (Nat.log2 L + 1) + 3) := by
      rw [pow_add]; omega
    omega
  have hlog_e : Nat.log2 (plEcapL cW isRB L + 1) < 2 * (Nat.log2 L + 1) + 3 :=
    (Nat.log2_lt (by omega)).mpr hecap
  have hlog_m : Nat.log2 (plML cW isRB L + 1) < Nat.log2 L + 2 := by
    have h1 : plML cW isRB L + 1 < 2 ^ (Nat.log2 L + 2) := by
      have hlt : 2 ^ (Nat.log2 L + 1) < 2 ^ (Nat.log2 L + 2) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      omega
    exact (Nat.log2_lt (by omega)).mpr h1
  unfold plBWL plBInL; dsimp only [planarInBits_eq, srchBFn_eq, srchEHi_eq, srchBShift_eq,
    srchBCat_eq, srchBIdx_eq]
  have hmul : cW * (Nat.log2 (plML cW isRB L + 1) + 1) ≤ cW * (2 * (Nat.log2 L + 1)) :=
    Nat.mul_le_mul_left cW (by omega)
  nlinarith

theorem plBWL_inO_encNat (cW : ℕ) (isRB : Bool) : plBWL cW isRB ≼ (fun L => (encNat L).length) := by
  refine ⟨2 * cW + 25, fun L => ?_⟩
  have h1 := plBWL_le_log2 cW isRB L
  have h2 := nat_log2_le_of_le_pow_size L
  nlinarith

theorem plLreachL_inO_encNat (cW : ℕ) (isRB : Bool) :
    plLreachL cW isRB ≼ (fun L => (encNat L).length) := by
  refine ⟨4, fun L => ?_⟩
  have hm := plML_le cW isRB L
  have hL1 : L + 1 ≤ 2 ^ (Nat.log2 L + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have hlt : plVL cW isRB L + 1 < 2 ^ (Nat.log2 L + 3) := by
    unfold plVL; dsimp only [planarV_eq]
    have : 2 ^ (Nat.log2 L + 3) = 4 * 2 ^ (Nat.log2 L + 1) := by rw [pow_add]; ring
    omega
  have h1 := (Nat.log2_lt (by omega)).mpr hlt
  have h2 := nat_log2_le_of_le_pow_size L
  dsimp only; unfold plLreachL; omega

theorem plBL_poly_bound (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plBL cW isRB L ≤ 8000 * 2 ^ cW * (L + 1) ^ (cW + 6) := by
  have hm := plML_le cW isRB L
  have h1 := two_pow_srchBFn_le (plEcapL cW isRB L) (plBInL cW isRB L)
  have h2 : (plEcapL cW isRB L + 1) ^ 3 ≤ 125 * (L + 1) ^ 6 := by
    have hsq : plEcapL cW isRB L + 1 ≤ 5 * (L + 1) ^ 2 := by
      unfold plEcapL; dsimp only [planarEcap_eq]; nlinarith
    calc _ ≤ (5 * (L + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hsq 3
      _ = 125 * (L + 1) ^ 6 := by rw [mul_pow, ← pow_mul]; ring
  have h3 : 2 ^ plBInL cW isRB L ≤ 2 ^ cW * (L + 1) ^ cW := by
    have ha := two_pow_mul_log2_le cW (plML cW isRB L)
    have hb : (2 * (plML cW isRB L + 1)) ^ cW ≤ (2 * (L + 1)) ^ cW :=
      Nat.pow_le_pow_left (by omega) cW
    calc 2 ^ plBInL cW isRB L ≤ (2 * (plML cW isRB L + 1)) ^ cW := ha
      _ ≤ (2 * (L + 1)) ^ cW := hb
      _ = 2 ^ cW * (L + 1) ^ cW := mul_pow 2 (L + 1) cW
  calc plBL cW isRB L ≤ 64 * (plEcapL cW isRB L + 1) ^ 3 * 2 ^ plBInL cW isRB L := h1
    _ ≤ 64 * (125 * (L + 1) ^ 6) * (2 ^ cW * (L + 1) ^ cW) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 64 h2) h3
    _ = 8000 * 2 ^ cW * (L + 1) ^ (cW + 6) := by rw [pow_add]; ring

theorem plMBL_poly_bound (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plMBL cW isRB L ≤ 8000 * 2 ^ cW * (L + 1) ^ (cW + 7) := by
  have hm := plML_le cW isRB L
  have hmult : plMultL cW isRB L ≤ L + 1 := by unfold plMultL; split_ifs <;> omega
  calc plMBL cW isRB L = plMultL cW isRB L * plBL cW isRB L := rfl
    _ ≤ (L + 1) * (8000 * 2 ^ cW * (L + 1) ^ (cW + 6)) :=
      Nat.mul_le_mul hmult (plBL_poly_bound cW isRB L)
    _ = 8000 * 2 ^ cW * (L + 1) ^ (cW + 7) := by rw [pow_succ']; ring

theorem plPmaxL_poly_bound (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plPmaxL cW isRB L ≤ 2 * (8040 * 2 ^ cW) ^ 4 * (L + 1) ^ (4 * cW + 28) := by
  have hm := plML_le cW isRB L
  have hlog : Nat.log2 (2 * plML cW isRB L) ≤ 2 * L :=
    (Nat.log2_le_self _).trans (by omega)
  have h1 : 2 * plML cW isRB L * (Nat.log2 (2 * plML cW isRB L) + 1) + 1 ≤ 6 * (L + 1) ^ 2 := by
    have hmul := Nat.mul_le_mul (show 2 * plML cW isRB L ≤ 2 * (L + 1) by omega)
      (show Nat.log2 (2 * plML cW isRB L) + 1 ≤ 2 * (L + 1) by omega)
    have hsq : 2 * (L + 1) * (2 * (L + 1)) = 4 * (L + 1) ^ 2 := by ring
    have h1p : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos L)
    omega
  have h2 : plDdegL cW isRB L ≤ 8000 * (2 ^ cW * (L + 1) ^ (cW + 7)) := by
    have hsub : plDdegL cW isRB L ≤ plMBL cW isRB L := Nat.sub_le _ 1
    have hbd := hsub.trans (plMBL_poly_bound cW isRB L)
    rwa [Nat.mul_assoc] at hbd
  have h6 : 6 * (L + 1) ^ 2 ≤ 6 * (2 ^ cW * (L + 1) ^ (cW + 7)) :=
    Nat.mul_le_mul_left 6 ((Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)).trans
      (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
  have h30 : 30 ≤ 30 * (2 ^ cW * (L + 1) ^ (cW + 7)) :=
    Nat.mul_le_mul_left 30 (Nat.mul_pos Nat.one_le_two_pow
      (Nat.one_le_pow _ _ (Nat.succ_pos L)))
  have hbase : 2 * plML cW isRB L * (Nat.log2 (2 * plML cW isRB L) + 1) + 1 +
      plDdegL cW isRB L + 30 ≤ (8040 * 2 ^ cW) * (L + 1) ^ (cW + 7) := by
    have hsum : 2 * plML cW isRB L * (Nat.log2 (2 * plML cW isRB L) + 1) + 1 +
        plDdegL cW isRB L + 30 ≤
        6 * (2 ^ cW * (L + 1) ^ (cW + 7)) + 8000 * (2 ^ cW * (L + 1) ^ (cW + 7)) +
          30 * (2 ^ cW * (L + 1) ^ (cW + 7)) :=
      Nat.add_le_add (Nat.add_le_add (h1.trans h6) h2) h30
    have h8036 : 6 * (2 ^ cW * (L + 1) ^ (cW + 7)) + 8000 * (2 ^ cW * (L + 1) ^ (cW + 7)) +
        30 * (2 ^ cW * (L + 1) ^ (cW + 7)) ≤ (8040 * 2 ^ cW) * (L + 1) ^ (cW + 7) := by
      rw [Nat.mul_assoc 8040, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide)
    exact hsum.trans h8036
  calc plPmaxL cW isRB L
      = 2 * (2 * plML cW isRB L * (Nat.log2 (2 * plML cW isRB L) + 1) + 1 +
          plDdegL cW isRB L + 30) ^ 4 := rfl
    _ ≤ 2 * ((8040 * 2 ^ cW) * (L + 1) ^ (cW + 7)) ^ 4 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 4)
    _ = 2 * ((8040 * 2 ^ cW) ^ 4 * (L + 1) ^ (4 * cW + 28)) := by
        rw [mul_pow, ← pow_mul, show (cW + 7) * 4 = 4 * cW + 28 by omega]
    _ = 2 * (8040 * 2 ^ cW) ^ 4 * (L + 1) ^ (4 * cW + 28) := (Nat.mul_assoc ..).symm

private theorem plPSWL_poly_bound_aux {cW M L : ℕ} {isRB : Bool}
    (hM1 : 1 ≤ M)
    (hV : plVL cW isRB L ≤ 2 * (L + 1))
    (hD1 : plDdegL cW isRB L + 1 ≤ M * (L + 1) ^ (cW + 7))
    (hP1 : plPmaxL cW isRB L + 1 ≤ M * (L + 1) ^ (4 * cW + 28))
    (hP2_1 : plP2L cW isRB L + 1 ≤ M * (L + 1) ^ (4 * cW + 28))
    (hB : plBL cW isRB L ≤ M ^ 8 * (L + 1) ^ (5 * (cW + 7) + 3 * (4 * cW + 28) + 30))
    (hMu : plMultL cW isRB L ≤ L + 1) :
    plPSWL cW isRB L ≤
      100000 * (M ^ 8 * (L + 1) ^ (5 * (cW + 7) + 3 * (4 * cW + 28) + 30)) := by
  let dB := cW + 7
  let dP := 4 * cW + 28
  let deg := 5 * dB + 3 * dP + 30
  set N := L + 1
  have hN1 : 1 ≤ N := Nat.succ_pos L
  have hpow_le : ∀ {a b : ℕ}, a ≤ b → N ^ a ≤ N ^ b := fun h => Nat.pow_le_pow_right hN1 h
  have hMpow_le : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right hM1 h
  set U := M ^ 8 * N ^ deg
  have hUnit : ∀ {a b : ℕ}, a ≤ 8 → b ≤ deg → M ^ a * N ^ b ≤ U := fun ha hb =>
    Nat.mul_le_mul (hMpow_le ha) (hpow_le hb)
  have h1U : 1 ≤ U := Nat.mul_pos (Nat.one_le_pow 8 M hM1) (Nat.one_le_pow deg N hN1)
  have hNu : N ≤ U := by
    calc N = 1 * N ^ 1 := by simp
      _ ≤ M ^ 8 * N ^ deg := Nat.mul_le_mul (Nat.one_le_pow 8 M hM1) (hpow_le (by omega))
  have hD1' : plDdegL cW isRB L + 1 ≤ M * N ^ dB := hD1
  have hP1' : plPmaxL cW isRB L + 1 ≤ M * N ^ dP := hP1
  have hP2_1' : plP2L cW isRB L + 1 ≤ M * N ^ dP := hP2_1
  have hB' : plBL cW isRB L ≤ U := hB
  have h3D1 : 3 * plDdegL cW isRB L + 1 ≤ 3 * (M * N ^ dB) := by omega
  set U7 := M ^ 7 * N ^ (5 * dB + 2 * dP + 10)
  have hCopy : plCopyWL cW isRB L ≤ 90000 * U7 := by
    have hbw := berkDetWidth_le (plP2L cW isRB L) (plVL cW isRB L) (3 * plDdegL cW isRB L)
    have hsw := binomSqrtWidth_le (plP2L cW isRB L) (plDdegL cW isRB L)
    have hP2sq : (plP2L cW isRB L + 1) ^ 2 ≤ M ^ 2 * N ^ (2 * dP) := by
      calc _ ≤ (M * N ^ dP) ^ 2 := Nat.pow_le_pow_left hP2_1' 2
        _ = M ^ 2 * N ^ (2 * dP) := by rw [mul_pow, ← pow_mul, mul_comm dP 2]
    set U1 := M * N ^ (dB + 1)
    have hN2 : (plVL cW isRB L + 1) * (3 * plDdegL cW isRB L + 1) + 1 ≤ 10 * U1 := by
      have h1 := Nat.mul_le_mul (show plVL cW isRB L + 1 ≤ 3 * N by omega) h3D1
      have heq : 3 * N * (3 * (M * N ^ dB)) = 9 * U1 := by
        dsimp only [U1]; rw [pow_succ' N dB]; ring
      have h1' : 1 ≤ U1 := Nat.mul_pos hM1 (Nat.one_le_pow _ N hN1)
      omega
    have hN2c : ((plVL cW isRB L + 1) * (3 * plDdegL cW isRB L + 1) + 1) ^ 3 ≤
        1000 * M ^ 3 * N ^ (3 * dB + 3) := by
      calc _ ≤ (10 * U1) ^ 3 := Nat.pow_le_pow_left hN2 3
        _ = 1000 * M ^ 3 * N ^ (3 * dB + 3) := by
            dsimp only [U1]; rw [mul_pow, mul_pow, ← pow_mul]; ring
    have hbk : berkDetWidth (plP2L cW isRB L) (plVL cW isRB L) (3 * plDdegL cW isRB L) ≤
        90000 * U7 := by
      have hV2 : plVL cW isRB L + 2 ≤ 4 * N := by omega
      have hVsq : plVL cW isRB L * plVL cW isRB L + 1 ≤ 5 * N ^ 2 := by
        have h1 : plVL cW isRB L * plVL cW isRB L ≤ (2 * N) * (2 * N) := Nat.mul_le_mul hV hV
        have h2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
        rw [show (2 * N) * (2 * N) = 4 * N ^ 2 by ring] at h1; omega
      set U5a := M ^ 5 * N ^ (3 * dB + 2 * dP + 4)
      have ht1 : 4 * (plVL cW isRB L + 2) *
          ((plVL cW isRB L + 1) * (3 * plDdegL cW isRB L + 1) + 1) ^ 3 *
          (plP2L cW isRB L + 1) ^ 2 + 1 ≤ 16001 * U5a := by
        have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hV2) hN2c) hP2sq
        have heq : 4 * (4 * N) * (1000 * M ^ 3 * N ^ (3 * dB + 3)) * (M ^ 2 * N ^ (2 * dP)) =
            16000 * U5a := by
          dsimp only [U5a]
          rw [show 3 * dB + 2 * dP + 4 = 1 + (3 * dB + 3) + 2 * dP by omega,
            pow_add N (1 + (3 * dB + 3)) (2 * dP), pow_add N 1 (3 * dB + 3), pow_one]; ring
        have h1' : 1 ≤ U5a := Nat.mul_pos (Nat.one_le_pow 5 M hM1) (Nat.one_le_pow _ N hN1)
        omega
      have hmA : (plVL cW isRB L * plVL cW isRB L + 1) *
          (4 * (plVL cW isRB L + 2) *
            ((plVL cW isRB L + 1) * (3 * plDdegL cW isRB L + 1) + 1) ^ 3 *
            (plP2L cW isRB L + 1) ^ 2 + 1) ≤ 80005 * U7 := by
        calc _ ≤ 5 * N ^ 2 * (16001 * U5a) := Nat.mul_le_mul hVsq ht1
          _ = 80005 * (M ^ 5 * N ^ (3 * dB + 2 * dP + 6)) := by
              dsimp only [U5a]
              rw [show 3 * dB + 2 * dP + 6 = 2 + (3 * dB + 2 * dP + 4) by omega,
                pow_add N 2 (3 * dB + 2 * dP + 4)]; ring
          _ ≤ 80005 * U7 := Nat.mul_le_mul_left 80005
              (Nat.mul_le_mul (hMpow_le (by omega)) (hpow_le (by omega)))
      have hmB : plVL cW isRB L * (3 * plDdegL cW isRB L + 1) * plP2L cW isRB L ≤ 6 * U7 := by
        calc _ ≤ (2 * N) * (3 * (M * N ^ dB)) * (M * N ^ dP) :=
              Nat.mul_le_mul (Nat.mul_le_mul hV h3D1) (by omega)
          _ = 6 * (M ^ 2 * N ^ (dB + dP + 1)) := by
              rw [show dB + dP + 1 = 1 + dB + dP by omega,
                pow_add N (1 + dB) dP, pow_add N 1 dB, pow_one]; ring
          _ ≤ 6 * U7 := Nat.mul_le_mul_left 6
              (Nat.mul_le_mul (hMpow_le (by omega)) (hpow_le (by omega)))
      omega
    have hsq : binomSqrtWidth (plP2L cW isRB L) (plDdegL cW isRB L) ≤ 90000 * U7 := by
      have hD2 : plDdegL cW isRB L + 2 ≤ 2 * (M * N ^ dB) := by
        have : 1 ≤ M * N ^ dB := Nat.mul_pos hM1 (Nat.one_le_pow dB N hN1); omega
      have hD2c : (plDdegL cW isRB L + 2) ^ 3 ≤ 8 * M ^ 3 * N ^ (3 * dB) := by
        calc _ ≤ (2 * (M * N ^ dB)) ^ 3 := Nat.pow_le_pow_left hD2 3
          _ = 8 * M ^ 3 * N ^ (3 * dB) := by rw [mul_pow, mul_pow, ← pow_mul]; ring
      set U6 := M ^ 6 * N ^ (4 * dB + 2 * dP)
      have htm : 4 * (plDdegL cW isRB L + 1) * (plDdegL cW isRB L + 2) ^ 3 *
          (plP2L cW isRB L + 1) ^ 2 + 1 ≤ 33 * U6 := by
        have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hD1') hD2c) hP2sq
        have heq : 4 * (M * N ^ dB) * (8 * M ^ 3 * N ^ (3 * dB)) * (M ^ 2 * N ^ (2 * dP)) =
            32 * U6 := by
          dsimp only [U6]
          rw [show 4 * dB + 2 * dP = dB + 3 * dB + 2 * dP by omega,
            pow_add N (dB + 3 * dB) (2 * dP), pow_add N dB (3 * dB)]; ring
        have h1' : 1 ≤ U6 := Nat.mul_pos (Nat.one_le_pow 6 M hM1) (Nat.one_le_pow _ N hN1)
        omega
      have hmulD : (plDdegL cW isRB L + 1) *
          (4 * (plDdegL cW isRB L + 1) * (plDdegL cW isRB L + 2) ^ 3 *
            (plP2L cW isRB L + 1) ^ 2 + 1) ≤ 33 * U7 := by
        calc _ ≤ (M * N ^ dB) * (33 * U6) := Nat.mul_le_mul hD1' htm
          _ = 33 * (M ^ 7 * N ^ (5 * dB + 2 * dP)) := by
              dsimp only [U6]
              rw [show 5 * dB + 2 * dP = dB + (4 * dB + 2 * dP) by omega,
                pow_add N dB (4 * dB + 2 * dP)]; ring
          _ ≤ 33 * U7 := Nat.mul_le_mul_left 33 (Nat.mul_le_mul_left _ (hpow_le (by omega)))
      have hD_U7 : plDdegL cW isRB L + 1 ≤ U7 :=
        hD1'.trans (Nat.mul_le_mul (by simpa [pow_one] using hMpow_le (a := 1) (b := 7) (by omega))
          (hpow_le (by omega)))
      omega
    unfold plCopyWL; dsimp only [parSqrtCopyW_eq]; exact max_le hbk hsq
  have hm1 : (plPmaxL cW isRB L + 1) * plCopyWL cW isRB L ≤ 90000 * U := by
    calc _ ≤ (M * N ^ dP) * (90000 * U7) := Nat.mul_le_mul hP1' hCopy
      _ = 90000 * (M ^ 8 * N ^ (5 * dB + 3 * dP + 10)) := by
          dsimp only [U7]
          rw [show 5 * dB + 3 * dP + 10 = dP + (5 * dB + 2 * dP + 10) by omega,
            pow_add N dP (5 * dB + 2 * dP + 10)]; ring
      _ ≤ 90000 * U := Nat.mul_le_mul_left 90000 (hUnit le_rfl (by omega))
  have hCarry : plCarry6L cW isRB L ≤ 3 * U := by
    unfold plCarry6L; omega
  change plCarry6L cW isRB L + (plPmaxL cW isRB L + 1) * plCopyWL cW isRB L ≤ 100000 * U
  omega

theorem plWtot_poly_bound (cW : ℕ) (isRB : Bool) :
    ∃ pW : Polynomial ℕ, ∀ L, plWtot cW isRB L ≤ pW.eval L := by
  let dB := cW + 7
  let dP := 4 * cW + 28
  let deg := 5 * dB + 3 * dP + 30
  have hM_ex : ∃ M : ℕ, 200 ≤ M ∧ 8000 * 2 ^ cW ≤ M ∧ 2 * (8040 * 2 ^ cW) ^ 4 + 1 ≤ M := by
    generalize 8000 * 2 ^ cW = a
    generalize 2 * (8040 * 2 ^ cW) ^ 4 = b
    exact ⟨a + b + 200, by omega, by omega, by omega⟩
  obtain ⟨M, hM200, hCM_le, hCP_le⟩ := hM_ex
  refine ⟨Polynomial.C (100000 * M ^ 8) * (Polynomial.X + Polynomial.C 1) ^ deg, fun L => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  set N := L + 1
  have hN1 : 1 ≤ N := Nat.succ_pos L
  have hM1 : 1 ≤ M := by omega
  have hpow_le : ∀ {a b : ℕ}, a ≤ b → N ^ a ≤ N ^ b := fun h => Nat.pow_le_pow_right hN1 h
  have hMpow_le : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right hM1 h
  set U := M ^ 8 * N ^ deg
  have hUnit : ∀ {a b : ℕ}, a ≤ 8 → b ≤ deg → M ^ a * N ^ b ≤ U := fun ha hb =>
    Nat.mul_le_mul (hMpow_le ha) (hpow_le hb)
  have h1U : 1 ≤ U := Nat.mul_pos (Nat.one_le_pow 8 M hM1) (Nat.one_le_pow deg N hN1)
  have hmL : plML cW isRB L ≤ L := plML_le cW isRB L
  have hm : plML cW isRB L ≤ N := hmL.trans (Nat.le_succ L)
  have hV : plVL cW isRB L ≤ 2 * N := by unfold plVL; dsimp only [planarV_eq]; omega
  have hE : plEcapL cW isRB L ≤ 4 * N ^ 2 := by
    unfold plEcapL; dsimp only [planarEcap_eq]
    have h1 : plML cW isRB L * plML cW isRB L ≤ N * N := Nat.mul_le_mul hm hm
    rw [mul_assoc, sq]; exact Nat.mul_le_mul_left 4 h1
  have hMB : plMBL cW isRB L ≤ M * N ^ dB :=
    (plMBL_poly_bound cW isRB L).trans (Nat.mul_le_mul_right _ hCM_le)
  have hB : plBL cW isRB L ≤ M * N ^ dB :=
    (Nat.le_mul_of_pos_left _ (plMultL_pos cW isRB L)).trans hMB
  have hD1 : plDdegL cW isRB L + 1 ≤ M * N ^ dB := by rw [plDdegL_add_one]; exact hMB
  have h3D1 : 3 * plDdegL cW isRB L + 1 ≤ 3 * (M * N ^ dB) := by omega
  have hP1 : plPmaxL cW isRB L + 1 ≤ M * N ^ dP := by
    have hNp : 1 ≤ N ^ dP := Nat.one_le_pow dP N hN1
    have h1 : plPmaxL cW isRB L + 1 ≤ (2 * (8040 * 2 ^ cW) ^ 4 + 1) * N ^ dP := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add (plPmaxL_poly_bound cW isRB L) hNp
    exact h1.trans (Nat.mul_le_mul_right _ hCP_le)
  have hP2_1 : plP2L cW isRB L + 1 ≤ M * N ^ dP := by
    unfold plP2L
    have hNp : 1 ≤ N ^ dP := Nat.one_le_pow dP N hN1
    have h3 : 3 ≤ M * N ^ dP := by
      have : 3 * 1 ≤ M * N ^ dP := Nat.mul_le_mul (by omega) hNp; omega
    rcases le_total (plPmaxL cW isRB L) 2 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; exact hP1
  have hNk : ∀ {k : ℕ}, k ≤ deg → N ^ k ≤ U := fun hk =>
    (hpow_le hk).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 8 M hM1))
  have hNu : N ≤ U := by simpa using hNk (k := 1) (by omega)
  have hBu : plBL cW isRB L ≤ U :=
    hB.trans (by simpa [pow_one] using hUnit (a := 1) (b := dB) (by omega) (by omega))
  have hMu : plMultL cW isRB L ≤ N := by unfold plMultL; split_ifs <;> omega
  have hKas : plKasEnd cW isRB L ≤ 100000 * U := by
    have hk := kasWidth_le (plEcapL cW isRB L)
    have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    have h2e : 2 * plEcapL cW isRB L + 1 ≤ 9 * N ^ 2 := by omega
    have h2e2 : 2 * plEcapL cW isRB L + 2 ≤ 10 * N ^ 2 := by omega
    have h2e4 : (2 * plEcapL cW isRB L + 1) * (2 * plEcapL cW isRB L + 1) ^ 3 ≤ 6561 * N ^ 8 := by
      calc (2 * plEcapL cW isRB L + 1) * (2 * plEcapL cW isRB L + 1) ^ 3
          = (2 * plEcapL cW isRB L + 1) ^ 4 := by ring
        _ ≤ (9 * N ^ 2) ^ 4 := Nat.pow_le_pow_left h2e 4
        _ = 6561 * N ^ 8 := by rw [mul_pow, ← pow_mul]; ring
    have hprod : (2 * plEcapL cW isRB L + 2) *
        (2 * (2 * plEcapL cW isRB L + 1) * (2 * plEcapL cW isRB L + 1) ^ 3 + 1) ≤
        131230 * N ^ 10 := by
      have h1 : 2 * (2 * plEcapL cW isRB L + 1) * (2 * plEcapL cW isRB L + 1) ^ 3 + 1 ≤
          13123 * N ^ 8 := by
        have hN8 : 1 ≤ N ^ 8 := Nat.one_le_pow 8 N hN1
        have h2a : 2 * (2 * plEcapL cW isRB L + 1) * (2 * plEcapL cW isRB L + 1) ^ 3 =
            2 * ((2 * plEcapL cW isRB L + 1) * (2 * plEcapL cW isRB L + 1) ^ 3) := by ring
        omega
      calc _ ≤ 10 * N ^ 2 * (13123 * N ^ 8) := Nat.mul_le_mul h2e2 h1
        _ = 131230 * N ^ 10 := by rw [show (10 : ℕ) = 2 + 8 by rfl, pow_add N 2 8]; ring
    have hM8 : 200 ≤ M ^ 8 :=
      hM200.trans (by simpa [pow_one] using hMpow_le (a := 1) (b := 8) (by omega))
    have hN10 : N ^ 10 ≤ N ^ deg := hpow_le (by omega)
    have hprodU : 131230 * N ^ 10 ≤ 1000 * U := by
      calc 131230 * N ^ 10 ≤ 200000 * N ^ 10 := Nat.mul_le_mul_right _ (by omega)
        _ = 1000 * (200 * N ^ 10) := by ring
        _ ≤ 1000 * (M ^ 8 * N ^ deg) := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul hM8 hN10)
    unfold plKasEnd; omega
  have hS3a : plS3aEnd cW isRB L ≤ 100000 * U := by
    have h1 : plEcapL cW isRB L * plVL cW isRB L * plVL cW isRB L ≤ 16 * N ^ 4 := by
      calc _ ≤ 4 * N ^ 2 * (2 * N) * (2 * N) := Nat.mul_le_mul (Nat.mul_le_mul hE hV) hV
        _ = 16 * N ^ 4 := by ring
    have hN4 := hNk (k := 4) (by omega); have hN2 := hNk (k := 2) (by omega)
    unfold plS3aEnd; omega
  have hS3b : plS3bEnd cW isRB L ≤ 100000 * U := by
    have h2L : 2 ^ plLreachL cW isRB L ≤ 6 * N := by
      have := two_pow_log2_succ_le (plVL cW isRB L); unfold plLreachL; omega
    have hV3 : (plVL cW isRB L + 1) ^ 3 ≤ 27 * N ^ 3 := by
      calc _ ≤ (3 * N) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 27 * N ^ 3 := by rw [mul_pow]; ring
    have hbi : boolImmWidth (plVL cW isRB L) (plLreachL cW isRB L) ≤ 162 * N ^ 4 + 1 := by
      dsimp only [boolImmWidth_eq]
      have h1 := Nat.mul_le_mul h2L hV3
      have heq : 6 * N * (27 * N ^ 3) = 162 * N ^ 4 := by ring
      omega
    have hN4 := hNk (k := 4) (by omega); have hN2 := hNk (k := 2) (by omega)
    unfold plS3bEnd; omega
  have hS5a : plS5aEnd cW isRB L ≤ 100000 * U := by
    have hVm : plVL cW isRB L * (plML cW isRB L + 1) ≤ 4 * N ^ 2 := by
      calc _ ≤ (2 * N) * (2 * N) := Nat.mul_le_mul hV (by omega)
        _ = 4 * N ^ 2 := by ring
    have hN2 := hNk (k := 2) (by omega)
    unfold plS5aEnd plOff5Le plOff5Ge; omega
  have hS5b : plS5bEnd cW isRB L ≤ 100000 * U := by
    have hEMB : plEcapL cW isRB L * plMBL cW isRB L ≤ 4 * U := by
      calc _ ≤ 4 * N ^ 2 * (M * N ^ dB) := Nat.mul_le_mul hE hMB
        _ = 4 * (M ^ 1 * N ^ (dB + 2)) := by rw [pow_one, pow_add N dB 2]; ring
        _ ≤ 4 * U := Nat.mul_le_mul_left 4 (hUnit (by omega) (by omega))
    have hEV : plEcapL cW isRB L * plVL cW isRB L ≤ 8 * U := by
      calc _ ≤ 4 * N ^ 2 * (2 * N) := Nat.mul_le_mul hE hV
        _ = 8 * N ^ 3 := by ring
        _ ≤ 8 * U := Nat.mul_le_mul_left 8 (hNk (k := 3) (by omega))
    have hVm : plVL cW isRB L * (plML cW isRB L + 1) ≤ 4 * U := by
      calc _ ≤ (2 * N) * (2 * N) := Nat.mul_le_mul hV (by omega)
        _ = 4 * N ^ 2 := by ring
        _ ≤ 4 * U := Nat.mul_le_mul_left 4 (hNk (k := 2) (by omega))
    have hN2 := hNk (k := 2) (by omega)
    unfold plS5bEnd plOff5bSz plOff5bOriN plOff5bOriP plOff5bE1 plOff5bE0 plOff5bK plOff5bT; omega
  have hS5c : plS5cEnd cW isRB L ≤ 100000 * U := by
    have hBlk : plBlk5c cW isRB L ≤ 16 * U := by
      unfold plBlk5c
      calc _ ≤ 4 * N ^ 2 * (2 * N) * (2 * N) * (M * N ^ dB) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hE hV) hV) hMB
        _ = 16 * (M ^ 1 * N ^ (dB + 4)) := by rw [pow_one, pow_add N dB 4]; ring
        _ ≤ 16 * U := Nat.mul_le_mul_left 16 (hUnit (by omega) (by omega))
    unfold plS5cEnd plOff5cP0 plOff5cEven plOff5cK; omega
  have hS8 : plS8End cW isRB L ≤ 100000 * U := by
    unfold plS8End
    have hm1 : (plPmaxL cW isRB L + 1) * plMBL cW isRB L ≤ U := by
      calc _ ≤ (M * N ^ dP) * (M * N ^ dB) := Nat.mul_le_mul hP1 hMB
        _ = M ^ 2 * N ^ (dP + dB) := by rw [pow_add N dP dB]; ring
        _ ≤ U := hUnit (by omega) (by omega)
    omega
  have hPSW : plPSWL cW isRB L ≤ 100000 * U :=
    plPSWL_poly_bound_aux hM1 hV hD1 hP1 hP2_1 hBu hMu
  have hgoal : 100000 * M ^ 8 * N ^ deg = 100000 * U := by dsimp only [U]; ring
  rw [hgoal]; unfold plWtot; omega

theorem plFanIn_poly_bound (cW : ℕ) (isRB : Bool) :
    ∃ pF : Polynomial ℕ, ∀ L,
      max (plWtot cW isRB L)
        (parSqrtFanInBound (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L)) ≤
        pF.eval L := by
  obtain ⟨pW, hpW⟩ := plWtot_poly_bound cW isRB
  let dB := cW + 7
  let dP := 4 * cW + 28
  have hM_ex : ∃ M : ℕ, 200 ≤ M ∧ 8000 * 2 ^ cW ≤ M ∧ 2 * (8040 * 2 ^ cW) ^ 4 + 1 ≤ M := by
    generalize 8000 * 2 ^ cW = a
    generalize 2 * (8040 * 2 ^ cW) ^ 4 = b
    exact ⟨a + b + 200, by omega, by omega, by omega⟩
  obtain ⟨M, hM200, hCM_le, hCP_le⟩ := hM_ex
  refine ⟨pW + Polynomial.C (200 * M ^ 4) * (Polynomial.X + Polynomial.C 1) ^ (dB + 3 * dP + 5),
    fun L => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  set N := L + 1
  have hN1 : 1 ≤ N := Nat.succ_pos L
  have hM1 : 1 ≤ M := by omega
  have hV : plVL cW isRB L ≤ 2 * N := by
    unfold plVL; dsimp only [planarV_eq]; have := plML_le cW isRB L; omega
  have hD1 : plDdegL cW isRB L + 1 ≤ M * N ^ dB := by
    rw [plDdegL_add_one]
    exact (plMBL_poly_bound cW isRB L).trans (Nat.mul_le_mul_right _ hCM_le)
  have hP2_1 : plP2L cW isRB L + 1 ≤ M * N ^ dP := by
    unfold plP2L
    have hNp : 1 ≤ N ^ dP := Nat.one_le_pow dP N hN1
    have h3 : 3 ≤ M * N ^ dP := by
      have : 3 * 1 ≤ M * N ^ dP := Nat.mul_le_mul (by omega) hNp; omega
    have hP1 : plPmaxL cW isRB L + 1 ≤ M * N ^ dP := by
      have h1 : plPmaxL cW isRB L + 1 ≤ (2 * (8040 * 2 ^ cW) ^ 4 + 1) * N ^ dP := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_le_add (plPmaxL_poly_bound cW isRB L) hNp
      exact h1.trans (Nat.mul_le_mul_right _ hCP_le)
    rcases le_total (plPmaxL cW isRB L) 2 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; exact hP1
  have hN2 : berkN2 (plVL cW isRB L) (3 * plDdegL cW isRB L) ≤ 9 * M * N ^ (dB + 1) := by
    dsimp only [berkN2_eq]
    calc (plVL cW isRB L + 1) * (3 * plDdegL cW isRB L + 1)
        ≤ (3 * N) * (3 * (M * N ^ dB)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 9 * M * N ^ (dB + 1) := by rw [pow_succ' N dB]; ring
  have hP3 : plP2L cW isRB L ^ 3 ≤ M ^ 3 * N ^ (3 * dP) := by
    calc _ ≤ (M * N ^ dP) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = M ^ 3 * N ^ (3 * dP) := by rw [mul_pow, ← pow_mul, mul_comm dP 3]
  have hP2sq : (plP2L cW isRB L + 1) ^ 2 ≤ M ^ 2 * N ^ (2 * dP) := by
    calc _ ≤ (M * N ^ dP) ^ 2 := Nat.pow_le_pow_left hP2_1 2
      _ = M ^ 2 * N ^ (2 * dP) := by rw [mul_pow, ← pow_mul, mul_comm dP 2]
  set UF := M ^ 4 * N ^ (dB + 3 * dP + 5)
  have hUnit : ∀ {a b : ℕ}, a ≤ 4 → b ≤ dB + 3 * dP + 5 → M ^ a * N ^ b ≤ UF := fun ha hb =>
    Nat.mul_le_mul (Nat.pow_le_pow_right hM1 ha) (Nat.pow_le_pow_right hN1 hb)
  have h1U : 1 ≤ UF := Nat.mul_pos (Nat.one_le_pow 4 M hM1) (Nat.one_le_pow _ N hN1)
  have hfb : parSqrtFanInBound (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L) ≤
      200 * UF := by
    dsimp only [parSqrtFanInBound_eq, binomSqrtFanInBound_eq]; dsimp only [immStepFanIn_eq]
    have ht1 : berkN2 (plVL cW isRB L) (3 * plDdegL cW isRB L) * plP2L cW isRB L ^ 3 ≤ 9 * UF := by
      calc _ ≤ (9 * M * N ^ (dB + 1)) * (M ^ 3 * N ^ (3 * dP)) := Nat.mul_le_mul hN2 hP3
        _ = 9 * (M ^ 4 * N ^ (dB + 3 * dP + 1)) := by
            rw [show dB + 3 * dP + 1 = (dB + 1) + 3 * dP by omega, pow_add N (dB + 1) (3 * dP)]
            ring
        _ ≤ 9 * UF := Nat.mul_le_mul_left 9 (hUnit le_rfl (by omega))
    have ht2 : berkN2 (plVL cW isRB L) (3 * plDdegL cW isRB L) * plP2L cW isRB L ≤ 9 * UF := by
      calc _ ≤ (9 * M * N ^ (dB + 1)) * (M * N ^ dP) := Nat.mul_le_mul hN2 (by omega)
        _ = 9 * (M ^ 2 * N ^ (dB + dP + 1)) := by
            rw [show dB + dP + 1 = (dB + 1) + dP by omega, pow_add N (dB + 1) dP]; ring
        _ ≤ 9 * UF := Nat.mul_le_mul_left 9 (hUnit (by omega) (by omega))
    have ht3 : (plDdegL cW isRB L + 1) * plP2L cW isRB L ^ 3 ≤ UF := by
      calc _ ≤ (M * N ^ dB) * (M ^ 3 * N ^ (3 * dP)) := Nat.mul_le_mul hD1 hP3
        _ = M ^ 4 * N ^ (dB + 3 * dP) := by rw [pow_add N dB (3 * dP)]; ring
        _ ≤ UF := hUnit le_rfl (by omega)
    have ht4 : (plDdegL cW isRB L + 1) * plP2L cW isRB L ≤ UF := by
      calc _ ≤ (M * N ^ dB) * (M * N ^ dP) := Nat.mul_le_mul hD1 (by omega)
        _ = M ^ 2 * N ^ (dB + dP) := by rw [pow_add N dB dP]; ring
        _ ≤ UF := hUnit (by omega) (by omega)
    have ht5 : (plDdegL cW isRB L + 1) * (plP2L cW isRB L + 1) ^ 2 ≤ UF := by
      calc _ ≤ (M * N ^ dB) * (M ^ 2 * N ^ (2 * dP)) := Nat.mul_le_mul hD1 hP2sq
        _ = M ^ 3 * N ^ (dB + 2 * dP) := by rw [pow_add N dB (2 * dP)]; ring
        _ ≤ UF := hUnit (by omega) (by omega)
    have ht6 : plDdegL cW isRB L ≤ UF :=
      (by omega : plDdegL cW isRB L ≤ M * N ^ dB).trans
        (by simpa [pow_one] using hUnit (a := 1) (b := dB) (by omega) (by omega))
    unfold plP2L at ht1 ht2 ht3 ht4 ht5; omega
  have hgoal : 200 * M ^ 4 * N ^ (dB + 3 * dP + 5) = 200 * UF := by dsimp only [UF]; ring
  rw [hgoal]; have := hpW L; omega

end PlanarCircuitParams

/-! ### 2. Logspace Computability of Planar Circuit Parameters -/

section PlanarParamsInSpace

private theorem plTestBitClamp_eq {d bit bW : ℕ} (h : bit < bW) :
    decide ((d / 2 ^ min bit bW) % 2 = 1) = Nat.testBit d bit := by
  rw [min_eq_left h.le, ← Nat.testBit_eq_decide_div_mod_eq]

theorem pl_sum_le_width {W : ℕ} {f : ℕ → ℕ} (hf : ∀ s, f s ≤ 1) :
    (∑ src : Fin W, f src.val) ≤ W :=
  (Finset.sum_le_sum fun src _ => hf src.val).trans (by simp)

theorem pww3_L :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => p.1) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  fst encNat (encPair encNat encNat)

theorem pww3_dst :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => p.2.1) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_comp_linear (fst encNat encNat) (snd encNat (encPair encNat encNat))

theorem pww3_src :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => p.2.2) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_comp_linear (snd encNat encNat) (snd encNat (encPair encNat encNat))

theorem pth2_L :
    ComputableInSpace (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  fst encNat encNat

theorem pth2_dst :
    ComputableInSpace (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  snd encNat encNat

theorem plift3 {f : ℕ → ℕ}
    (hf : ComputableInSpace f encNat encNat (fun L => (encNat L).length)) :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => f p.1) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_comp_linear hf pww3_L

theorem plift2 {f : ℕ → ℕ}
    (hf : ComputableInSpace f encNat encNat (fun L => (encNat L).length)) :
    ComputableInSpace (fun p : ℕ × ℕ => f p.1) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  budget_comp_linear hf pth2_L

theorem pconst3 (k : ℕ) :
    ComputableInSpace (fun _ : ℕ × ℕ × ℕ => k) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_const (encB := encNat) k

theorem pconst2 (k : ℕ) :
    ComputableInSpace (fun _ : ℕ × ℕ => k) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  budget_const (encB := encNat) k

theorem pconst3B (b : Bool) :
    ComputableInSpace (fun _ : ℕ × ℕ × ℕ => b) (encPair encNat (encPair encNat encNat)) encBool
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_const (encB := encBool) b

theorem pconst2B (b : Bool) :
    ComputableInSpace (fun _ : ℕ × ℕ => b) (encPair encNat encNat) encBool
      (fun p => (encPair encNat encNat p).length) :=
  budget_const (encB := encBool) b

theorem budget_plML (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plML cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_strictMonoFloor (budget_planarQLen0 cW isRB)

theorem budget_plVL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plVL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natMul (budget_const (encB := encNat) 2) (budget_plML cW isRB)

theorem budget_plEcapL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plEcapL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  (budget_comp_linear budget_planarEcap (budget_plML cW isRB)).of_enc_eq fun _ => rfl

theorem budget_plDkasL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plDkasL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natMul (budget_const (encB := encNat) 2) (budget_plEcapL cW isRB)

theorem budget_plBInL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plBInL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  (budget_comp_linear (budget_planarInBits cW) (budget_plML cW isRB)).of_enc_eq fun _ => rfl

theorem budget_plBWL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plBWL cW isRB) encNat encNat (fun L => (encNat L).length) := by
  have hE := budget_plEcapL cW isRB
  have hbIdx := budget_natSucc (budget_natLog2 (budget_natSucc hE))
  have hbCat := budget_natSucc hbIdx
  have hbShift := budget_natSucc (budget_natAdd hbCat hbIdx)
  have heHi := budget_natAdd (budget_natAdd hbIdx (budget_plBInL cW isRB)) hbShift
  exact (budget_natSucc heHi).of_enc_eq fun _ => rfl

theorem budget_plBL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plBL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_twoPow (budget_plBWL cW isRB) (plBWL_inO_encNat cW isRB)

theorem budget_plMultL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plMultL cW isRB) encNat encNat (fun L => (encNat L).length) := by
  cases isRB
  · exact (budget_const (encB := encNat) 1).of_enc_eq fun _ => rfl
  · exact (budget_natSucc (budget_plML cW true)).of_enc_eq fun _ => rfl

theorem budget_plMBL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plMBL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natMul (budget_plMultL cW isRB) (budget_plBL cW isRB)

theorem budget_plDdegL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plDdegL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natPred (budget_plMBL cW isRB)

theorem budget_plPmaxL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plPmaxL cW isRB) encNat encNat (fun L => (encNat L).length) := by
  have hV := budget_plVL cW isRB
  have hbase := budget_natAdd
    (budget_natAdd (budget_natSucc (budget_natMul hV (budget_natSucc (budget_natLog2 hV))))
      (budget_plDdegL cW isRB))
    (budget_const (encB := encNat) 30)
  exact (budget_natMul (budget_const (encB := encNat) 2) (budget_natPow hbase 4)).of_enc_eq
    fun _ => rfl

theorem budget_plLreachL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plLreachL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natSucc (budget_natLog2 (budget_natSucc (budget_plVL cW isRB)))

theorem budget_plNInstL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plNInstL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  (budget_comp_linear (budget_planarGenInstLen cW isRB) (budget_plML cW isRB)).of_enc_eq
    fun _ => rfl

theorem budget_plOffRedL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOffRedL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  (budget_comp_linear (budget_planarInstLen cW) (budget_plML cW isRB)).of_enc_eq fun _ => rfl

theorem budget_plOffTL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOffTL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plNInstL cW isRB)
    (budget_natMul (budget_plEcapL cW isRB) (budget_plBWL cW isRB))

theorem budget_plCarry6L (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plCarry6L cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natSucc (budget_natAdd (budget_plBL cW isRB) (budget_plMultL cW isRB))

theorem budget_plCopyWL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plCopyWL cW isRB) encNat encNat (fun L => (encNat L).length) := by
  have hP2 := budget_natMax (budget_plPmaxL cW isRB) (budget_const (encB := encNat) 2)
  have hV := budget_plVL cW isRB
  have hD := budget_plDdegL cW isRB
  have h3D := budget_natMul (budget_const (encB := encNat) 3) hD
  exact (budget_natMax
    (budget_comp_linear (f := fun L => (max (plPmaxL cW isRB L) 2, plVL cW isRB L,
      3 * plDdegL cW isRB L)) berkParam_Wtot_inSpace (budget_prod hP2 (budget_prod hV h3D)))
    (budget_comp_linear (f := fun L => (max (plPmaxL cW isRB L) 2, plDdegL cW isRB L))
      sq_hWtot_inSpace (budget_prod hP2 hD))).of_enc_eq fun _ => rfl

theorem budget_plPSWL (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plPSWL cW isRB) encNat encNat (fun L => (encNat L).length) :=
  (budget_natAdd (budget_plCarry6L cW isRB)
    (budget_natMul (budget_natSucc (budget_plPmaxL cW isRB)) (budget_plCopyWL cW isRB))).of_enc_eq
    fun _ => rfl

theorem hidL : ComputableInSpace (fun L : ℕ => L) encNat encNat (fun L => (encNat L).length) :=
  budget_id ⟨1, fun _ => by simp⟩

theorem budget_plKasEnd (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plKasEnd cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd hidL (budget_comp_linear kas_hWtot_inSpace (budget_plEcapL cW isRB))

theorem budget_plS3aEnd (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plS3aEnd cW isRB) encNat encNat (fun L => (encNat L).length) :=
  let hE := budget_plEcapL cW isRB; let hV := budget_plVL cW isRB
  budget_natAdd (budget_natAdd hidL hE) (budget_natMul (budget_natMul hE hV) hV)

theorem budget_plS3bEnd (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plS3bEnd cW isRB) encNat encNat (fun L => (encNat L).length) :=
  let hE := budget_plEcapL cW isRB; let hV := budget_plVL cW isRB
  let h2L := budget_twoPow (budget_plLreachL cW isRB) (plLreachL_inO_encNat cW isRB)
  budget_natAdd (budget_natAdd hidL hE)
    (budget_natSucc (budget_natMul h2L (budget_natPow (budget_natSucc hV) 3)))

theorem budget_plOff5Ge (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5Ge cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natMul (budget_const (encB := encNat) 2) (budget_natAdd hidL (budget_plEcapL cW isRB))

theorem budget_plOff5Le (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5Le cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5Ge cW isRB)
    (budget_natMul (budget_plVL cW isRB) (budget_natSucc (budget_plML cW isRB)))

theorem budget_plS5aEnd (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plS5aEnd cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5Le cW isRB)
    (budget_natMul (budget_plVL cW isRB) (budget_natSucc (budget_plML cW isRB)))

theorem budget_plOff5bT (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5bT cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natMul (budget_plEcapL cW isRB) (budget_plMBL cW isRB)

theorem budget_plOff5bK (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5bK cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5bT cW isRB) (budget_plBL cW isRB)

theorem budget_plOff5bE0 (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5bE0 cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5bK cW isRB) (budget_plMultL cW isRB)

theorem budget_plOff5bE1 (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5bE1 cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5bE0 cW isRB)
    (budget_natMul (budget_plEcapL cW isRB) (budget_plVL cW isRB))

theorem budget_plOff5bOriP (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5bOriP cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5bE1 cW isRB)
    (budget_natMul (budget_plEcapL cW isRB) (budget_plVL cW isRB))

theorem budget_plOff5bOriN (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5bOriN cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5bOriP cW isRB) (budget_plEcapL cW isRB)

theorem budget_plOff5bSz (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5bSz cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5bOriN cW isRB) (budget_plEcapL cW isRB)

theorem budget_plS5bEnd (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plS5bEnd cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5bSz cW isRB)
    (budget_natMul (budget_plVL cW isRB) (budget_natSucc (budget_plML cW isRB)))

theorem budget_plOff5cEven (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5cEven cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plBL cW isRB) (budget_plMultL cW isRB)

theorem budget_plOff5cP0 (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plOff5cP0 cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5cEven cW isRB) (budget_plVL cW isRB)

theorem budget_plBlk5c (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plBlk5c cW isRB) encNat encNat (fun L => (encNat L).length) :=
  let hV := budget_plVL cW isRB
  budget_natMul (budget_natMul (budget_natMul (budget_plEcapL cW isRB) hV) hV)
    (budget_plMBL cW isRB)

theorem budget_plS5cEnd (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plS5cEnd cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_plOff5cP0 cW isRB)
    (budget_natMul (budget_const (encB := encNat) 4) (budget_plBlk5c cW isRB))

theorem budget_plS8End (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plS8End cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natMul (budget_natSucc (budget_plPmaxL cW isRB)) (budget_plMBL cW isRB)

theorem budget_plWtot (cW : ℕ) (isRB : Bool) :
    ComputableInSpace (plWtot cW isRB) encNat encNat (fun L => (encNat L).length) :=
  budget_natMax (budget_natMax (budget_plKasEnd cW isRB) (budget_plS3aEnd cW isRB))
    (budget_natMax (budget_natMax (budget_plS3bEnd cW isRB) (budget_plS5aEnd cW isRB))
      (budget_natMax (budget_natMax (budget_plS5bEnd cW isRB) (budget_plS5cEnd cW isRB))
        (budget_natMax (budget_plPSWL cW isRB)
          (budget_natMax (budget_plS8End cW isRB) (budget_const (encB := encNat) 1)))))

end PlanarParamsInSpace

end Papers.arxiv_2512_09374
