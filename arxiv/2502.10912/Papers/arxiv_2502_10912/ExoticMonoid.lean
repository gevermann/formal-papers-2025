/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.MonoidRootTypes

/-!
# Exotic Left Monoid Actions

Remark `\label{r:exoticmonoid}` and Equation `\label{eq:firstSh}` of Colarusso--Evens
(`arXiv:2502.10912`, Section 5.3) over an infinite field $K$.

## Main declarations

* `Papers.arxiv_2502_10912.minimalParabolic_orbit_stdLine_pred_eq_union`,
  `Papers.arxiv_2502_10912.isOpen_borelLineOrb_in_minimalParabolic_orbit_succ`,
  `Papers.arxiv_2502_10912.leftParabolicLineStab_pred_le_shiftedBorel`,
  `Papers.arxiv_2502_10912.minimalParabolic_smul_pair_inter_borelLineOrb_eq`: Zariski
  open-orbit geometry for $P_{i-1} \cdot [e_i] = \mathcal{O}_{i-1} \cup \mathcal{O}_i$ and the
  inclusion $\mathrm{Stab}_{P_{i-1}}([e_i]) \le B^i$.
* `Papers.arxiv_2502_10912.stabExoticLeftMonoidOp`,
  `Papers.arxiv_2502_10912.stabExoticLeftMonoidOp_def`,
  `Papers.arxiv_2502_10912.stabExoticLeftMonoidOp_mk_spec`,
  `Papers.arxiv_2502_10912.exoticAlphaPredAction`,
  `Papers.arxiv_2502_10912.shareshianMap_stabExoticLeftMonoidOp`,
  `Papers.arxiv_2502_10912.standardizedShareshianMap_stabExoticLeftMonoidOp`,
  `Papers.arxiv_2502_10912.exoticAlphaPred_not_complexStable`,
  `Papers.arxiv_2502_10912.exoticAlphaPred_hasLeftRootType_noncompactImaginary_iff`,
  `Papers.arxiv_2502_10912.exoticAlphaPred_hasLeftRootType_real_or_complexUnstable_iff`,
  `Papers.arxiv_2502_10912.isShareshianPair_exoticAlphaPredAction`,
  `Papers.arxiv_2502_10912.standardizedExoticAlphaIAction`,
  `Papers.arxiv_2502_10912.isStandardizedShareshianPair_exoticAlphaPred`,
  `Papers.arxiv_2502_10912.isStandardizedShareshianPair_exoticAlphaI`: geometric and combinatorial
  exotic left actions by $\alpha_{i-1}$ and $\alpha_1^i$.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`):

* `\label{r:exoticmonoid}`, `\label{eq:firstSh}`: `minimalParabolic_orbit_stdLine_pred_eq_union`,
  `isOpen_borelLineOrb_in_minimalParabolic_orbit_succ`,
  `leftParabolicLineStab_pred_le_shiftedBorel`,
  `minimalParabolic_smul_pair_inter_borelLineOrb_eq`, `stabExoticLeftMonoidOp`,
  `stabExoticLeftMonoidOp_def`, `stabExoticLeftMonoidOp_mk_spec`, `exoticAlphaPredAction`,
  `shareshianMap_stabExoticLeftMonoidOp`, `standardizedShareshianMap_stabExoticLeftMonoidOp`,
  `exoticAlphaPred_not_complexStable`,
  `exoticAlphaPred_hasLeftRootType_noncompactImaginary_iff`,
  `exoticAlphaPred_hasLeftRootType_real_or_complexUnstable_iff`,
  `isShareshianPair_exoticAlphaPredAction`, `standardizedExoticAlphaIAction`,
  `isStandardizedShareshianPair_exoticAlphaPred`, `isStandardizedShareshianPair_exoticAlphaI`.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Matrix.GeneralLinearGroup Module Module.CompleteFlag

section ExoticMonoid

variable {K : Type*} [Field K] {n : ℕ}

/-- For $i > 0$ ($k = i - 1$), $P_{i-1} \cdot [e_i] = \mathcal{O}_{i-1} \cup \mathcal{O}_i$,
so $B \cdot [e_i] = \mathcal{O}_i$ is Zariski-open in $P_{i-1} \cdot [e_i]$
(Remark `\label{r:exoticmonoid}`). -/
theorem minimalParabolic_orbit_stdLine_pred_eq_union (k : Fin (n - 1)) :
    MulAction.orbit (minimalParabolic n K k)
        (stdLine K (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n)) =
      borelLineOrb K (⟨k.val, by have := k.isLt; omega⟩ : Fin n) ∪
        borelLineOrb K (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n) := by
  let k₀ : Fin n := ⟨k.val, by have := k.isLt; omega⟩
  let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  have hlt_ki : k₀ < i := Fin.lt_def.2 (Nat.lt_succ_self k.val)
  change MulAction.orbit (minimalParabolic n K k) (stdLine K i) =
    borelLineOrb K k₀ ∪ borelLineOrb K i
  ext L; induction L using Projectivization.ind with | h v hv =>
  rw [Set.mem_union, mem_borelLineOrb_iff, mem_borelLineOrb_iff]
  constructor
  · rintro ⟨p, hp⟩
    have hmk : (p : GL (Fin n) K) • stdLine K i =
        Projectivization.mk K ((p : GL (Fin n) K) • (Pi.single i (1 : K) : Fin n → K))
          ((smul_ne_zero_iff_ne (p : GL (Fin n) K)).2
            (by intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i))) := by
      rw [stdLine_def]; rfl
    dsimp only at hp
    rw [Subgroup.smul_def, hmk] at hp
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v _ hv _).1 hp.symm
    have hv_eq (r : Fin n) : c.1 * (p.1 : Matrix (Fin n) (Fin n) K) r i = v r := by
      have h1 := congrFun hc r
      simpa [Units.smul_def, Matrix.mulVec_single_one, Matrix.col_apply] using h1
    have hgt : ∀ j : Fin n, i < j → v j = 0 := fun j hj ↦ by
      rw [← hv_eq j, mem_minimalParabolic_iff.1 p.2 j i hj (by
        rintro ⟨_, h2⟩; dsimp [i] at h2; omega), mul_zero]
    by_cases h1 : v i = 0
    · left; refine ⟨?_, fun j hj ↦ ?_⟩
      · intro h0
        have hcol_gt : ∀ r : Fin n, k₀ ≤ r →
            (p.1 : Matrix (Fin n) (Fin n) K) r i = 0 := fun r hr ↦ by
          rcases lt_or_eq_of_le hr with hlt | rfl
          · have hle : k.val + 1 ≤ r.val := hlt
            rcases lt_or_eq_of_le hle with hlt' | heq
            · exact (mul_eq_zero.1 ((hv_eq r).trans (hgt r (Fin.lt_def.2 hlt')))).resolve_left
                c.ne_zero
            · have hr' : r = i := Fin.ext heq.symm
              rw [hr']; exact (mul_eq_zero.1 ((hv_eq i).trans h1)).resolve_left c.ne_zero
          · exact (mul_eq_zero.1 ((hv_eq k₀).trans h0)).resolve_left c.ne_zero
        have h11 := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i i) p.1.inv_val
        rw [Matrix.one_apply_eq, Matrix.mul_apply] at h11
        have hsum0 : ∑ m : Fin n, ((p.1⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i m *
            (p.1 : Matrix (Fin n) (Fin n) K) m i = 0 := Finset.sum_eq_zero fun m _ ↦ by
          by_cases hm : k₀ ≤ m
          · rw [hcol_gt m hm, mul_zero]
          · push Not at hm
            rw [mem_minimalParabolic_iff.1 (inv_mem p.2) i m
              (lt_trans hm hlt_ki) (fun ⟨_, h2⟩ ↦ by
                have : m.val < k.val := hm; omega), zero_mul]
        exact one_ne_zero (h11.symm.trans hsum0)
      · have hj' : k.val + 1 ≤ j.val := hj
        rcases lt_or_eq_of_le hj' with hlt | heq
        · exact hgt j (Fin.lt_def.2 hlt)
        · exact (Fin.ext heq.symm : j = i) ▸ h1
    · exact Or.inr ⟨h1, hgt⟩
  · rintro (⟨h0, hgt⟩ | ⟨h1, hgt⟩)
    · have hm0 : Projectivization.mk K v hv ∈ borelLineOrb K k₀ :=
        (mem_borelLineOrb_iff K k₀ hv).2 ⟨h0, hgt⟩
      rw [borelLineOrb_def] at hm0
      obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hm0
      refine ⟨⟨b.1 * swapGL K k, mul_mem (upperTriangularGroup_le_minimalParabolic n K k b.2)
        (swapGL_mem_minimalParabolic K k)⟩, ?_⟩
      change (b.1 * swapGL K k) • stdLine K i = _
      have hsw_line : swapGL K k • stdLine K i = stdLine K k₀ := by
        have hmk : swapGL K k • stdLine K i =
            Projectivization.mk K (swapGL K k • (Pi.single i (1 : K) : Fin n → K))
              ((smul_ne_zero_iff_ne (swapGL K k)).2
                (by intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i))) := by
          rw [stdLine_def]; rfl
        rw [hmk, stdLine_def, Projectivization.mk_eq_mk_iff]
        refine ⟨1, ?_⟩; rw [one_smul]; symm
        change (swapGL K k : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single i (1 : K) : Fin n → K) = _
        rw [swapGL_def, permutationGL_mulVec]; ext r
        simp [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff, k₀, i]
      rw [mul_smul, hsw_line, ← Subgroup.smul_def, hb]
    · have hm1 : Projectivization.mk K v hv ∈ borelLineOrb K i :=
        (mem_borelLineOrb_iff K i hv).2 ⟨h1, hgt⟩
      rw [borelLineOrb_def] at hm1
      obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hm1
      exact ⟨⟨b.1, upperTriangularGroup_le_minimalParabolic n K k b.2⟩, hb⟩

/-- Remark `\label{r:exoticmonoid}`: $B \cdot [e_{k+1}]$ is relatively Zariski-open in
$P_k \cdot [e_{k+1}]$. -/
theorem isOpen_borelLineOrb_in_minimalParabolic_orbit_succ (k : Fin (n - 1)) :
    ∃ U : Set (Projectivization K (Fin n → K)),
      @IsOpen _ (Projectivization.projectivizationZariskiTopology n K) U ∧
        MulAction.orbit (minimalParabolic n K k)
            (stdLine K (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n)) ∩ U =
          borelLineOrb K (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n) := by
  rw [minimalParabolic_orbit_stdLine_pred_eq_union, borelLineOrb_eq_schubertStratum,
    borelLineOrb_eq_schubertStratum]
  exact Projectivization.exists_isOpen_inter_schubertStratum_union_succ k

/-- Remark `\label{r:exoticmonoid}`: for $i = k + 1$, the parabolic line stabilizer
$\mathrm{Stab}_{P_k}([e_i])$ is contained in the shifted Borel subgroup
$B^i = \sigma_i B \sigma_i^{-1}$, so the exotic left action by $\alpha_{i-1}$ fixes the second
factor $u^i$. -/
theorem leftParabolicLineStab_pred_le_shiftedBorel (k : Fin (n - 1)) :
    leftParabolicLineStab K ⟨k.val + 1, by have := k.isLt; omega⟩ k ≤
      shiftedBorel K ⟨k.val + 1, by have := k.isLt; omega⟩ := by
  have hklt : k.val + 1 < n := by have := k.isLt; omega
  let i : Fin n := ⟨k.val + 1, hklt⟩
  intro s hs
  obtain ⟨hsP, hscol⟩ := (mem_leftParabolicLineStab_iff i k).1 hs
  rw [mem_shiftedBorel_iff]
  intro r c hcr
  by_cases hci : c = i
  · subst hci
    exact hscol r (fun hri ↦ by rw [hri] at hcr; exact lt_irrefl _ hcr)
  · have hri : r ≠ i := by
      rintro rfl
      have hnz : NeZero n := ⟨by omega⟩
      rw [iCycle_symm_apply_self] at hcr
      exact (Fin.not_lt.2 (Fin.zero_le _)) hcr
    have hlt_rc : c < r := by
      rcases lt_or_gt_of_ne hci with hclt | hcgt <;> rcases lt_or_gt_of_ne hri with hrlt | hrgt
      · have hc1 : (iCycle i)⁻¹ c = ⟨c.val + 1, by omega⟩ := iCycle_symm_apply_of_lt hclt
        have hr1 : (iCycle i)⁻¹ r = ⟨r.val + 1, by omega⟩ := iCycle_symm_apply_of_lt hrlt
        have hlt1 : (⟨c.val + 1, by omega⟩ : Fin n) < ⟨r.val + 1, by omega⟩ := by
          rw [← hc1, ← hr1]; exact hcr
        exact Fin.lt_def.2 (Nat.succ_lt_succ_iff.1 hlt1)
      · exact lt_trans hclt hrgt
      · have hc1 : (iCycle i)⁻¹ c = c := iCycle_symm_apply_of_gt hcgt
        have hr1 : (iCycle i)⁻¹ r = ⟨r.val + 1, by omega⟩ := iCycle_symm_apply_of_lt hrlt
        have hlt1 : c < (⟨r.val + 1, by omega⟩ : Fin n) := by rw [← hc1, ← hr1]; exact hcr
        have hcv : i.val < c.val := hcgt
        have hrv : c.val < r.val + 1 := hlt1
        omega
      · rw [iCycle_symm_apply_of_gt hcgt, iCycle_symm_apply_of_gt hrgt] at hcr
        exact hcr
    exact mem_minimalParabolic_iff.1 hsP r c hlt_rc (fun ⟨_, hck⟩ ↦ by
      have hiv : i.val = k.val + 1 := rfl
      exact hci (Fin.ext (by omega)))

/-- Remark `\label{r:exoticmonoid}`: intersecting $(P_k \cdot (\mathcal{F}, [e_{k+1}]))$ with the
Zariski-open locus $\mathrm{Fl}_n \times \mathcal{O}_{k+1}$ cuts out pairs
$(b s \cdot \mathcal{F}, b \cdot [e_{k+1}])$ with $b \in B$ and
$s \in \mathrm{Stab}_{P_k}([e_{k+1}])$, whose first-factor fiber is the irreducible orbit
$\mathrm{Stab}_{P_k}([e_{k+1}]) \cdot \mathcal{F}$. -/
theorem minimalParabolic_smul_pair_inter_borelLineOrb_eq (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    {q : CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K) |
        (∃ p ∈ minimalParabolic n K k, q = (p • F, p • stdLine K i)) ∧
          q.2 ∈ borelLineOrb K i} =
      {q | ∃ b ∈ TauCeti.upperTriangularGroup (Fin n) K,
        ∃ s ∈ leftParabolicLineStab K i k, q = (b • (s • F), b • stdLine K i)} := by
  let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  ext ⟨G, L⟩
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p, hpP, rfl, rfl⟩, hpL⟩
    rw [borelLineOrb_def] at hpL
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hpL
    have hs_mem : b.1⁻¹ * p ∈ leftParabolicLineStab K i k := by
      rw [leftParabolicLineStab_def, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
      refine ⟨mul_mem (inv_mem (upperTriangularGroup_le_minimalParabolic n K k b.2)) hpP, ?_⟩
      change (b.1⁻¹ * p) • stdLine K i = stdLine K i
      have hb' : b.1 • stdLine K i = p • stdLine K i := hb
      rw [mul_smul, ← hb', inv_smul_smul]
    exact ⟨b.1, b.2, b.1⁻¹ * p, hs_mem,
      by rw [← mul_smul, mul_inv_cancel_left], hb.symm⟩
  · rintro ⟨b, hb, s, hs, rfl, rfl⟩
    have hsP : s ∈ minimalParabolic n K k := ((mem_leftParabolicLineStab_iff i k).1 hs).1
    have hsL : s • stdLine K i = stdLine K i :=
      MulAction.mem_stabilizer_iff.1 ((leftParabolicLineStab_def K i k ▸ hs).2)
    refine ⟨⟨b * s, mul_mem (upperTriangularGroup_le_minimalParabolic n K k hb) hsP,
      (mul_smul b s F).symm, ?_⟩, ?_⟩
    · rw [mul_smul, hsL]
    · rw [borelLineOrb_def]; exact ⟨⟨b, hb⟩, rfl⟩

variable (K)

/-- Remark `\label{r:exoticmonoid}`: geometric exotic left monoid action by $\alpha_{i-1}$ on
$S_i$-orbits ($i = k + 1$), sending $Q = S_i \cdot \mathcal{F}$ to the unique Zariski-open dense
$S_i$-orbit inside $\mathrm{Stab}_{P_k}([e_i]) \cdot \mathcal{F}$. -/
@[expose] noncomputable def stabExoticLeftMonoidOp [Infinite K] {n : ℕ} (k : Fin (n - 1)) :
    MulAction.orbitRel.Quotient (borelLineStab (n := n) K ⟨k.val + 1, by omega⟩)
        (CompleteFlag K n (Fin n → K)) →
      MulAction.orbitRel.Quotient (borelLineStab (n := n) K ⟨k.val + 1, by omega⟩)
        (CompleteFlag K n (Fin n → K)) := fun q ↦
  let F' : CompleteFlag K n (Fin n → K) := Classical.choose
    (existsUnique_open_stabOrbit_in_leftParabolicLineStab_orbit
      (K := K) (n := n) ⟨k.val + 1, by omega⟩ k (Quotient.out q)).exists.choose_spec.1
  Quotient.mk'' F'

variable {K}

/-- Definitional unfolding of `stabExoticLeftMonoidOp`. -/
theorem stabExoticLeftMonoidOp_def [Infinite K] (k : Fin (n - 1))
    (q : MulAction.orbitRel.Quotient (borelLineStab (n := n) K ⟨k.val + 1, by omega⟩)
      (CompleteFlag K n (Fin n → K))) :
    stabExoticLeftMonoidOp K k q =
      let F' : CompleteFlag K n (Fin n → K) := Classical.choose
        (existsUnique_open_stabOrbit_in_leftParabolicLineStab_orbit
          (K := K) (n := n) ⟨k.val + 1, by omega⟩ k (Quotient.out q)).exists.choose_spec.1
      Quotient.mk'' F' :=
  rfl

/-- Characteristic open-orbit specification of `stabExoticLeftMonoidOp` on any representative
flag $F$. -/
theorem stabExoticLeftMonoidOp_mk_spec [Infinite K] (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let _ := completeFlagZariskiTopology n K
    let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    let Y := MulAction.orbit (leftParabolicLineStab K i k) F
    ∃ F' ∈ Y, stabExoticLeftMonoidOp K k (Quotient.mk'' F) = Quotient.mk'' F' ∧
      (∃ U : Set (CompleteFlag K n (Fin n → K)),
        IsOpen U ∧ Y ∩ U = MulAction.orbit (borelLineStab K i) F') ∧
      Y ⊆ closure (MulAction.orbit (borelLineStab K i) F') := by
  let _ := completeFlagZariskiTopology n K
  let i : Fin n := ⟨k.val + 1, by omega⟩
  let q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) :=
    Quotient.mk'' F
  have hY : MulAction.orbit (leftParabolicLineStab K i k) (Quotient.out q) =
      MulAction.orbit (leftParabolicLineStab K i k) F := by
    obtain ⟨s, hs⟩ := Quotient.exact' (Quotient.out_eq' q)
    exact MulAction.orbit_eq_iff.2 ⟨⟨s.1, borelLineStab_le_leftParabolicLineStab K i k s.2⟩, hs⟩
  let hex :=
    existsUnique_open_stabOrbit_in_leftParabolicLineStab_orbit (K := K) i k (Quotient.out q)
  have hF' := Classical.choose_spec hex.exists.choose_spec.1
  obtain ⟨U, hU, hUQ⟩ := hex.exists.choose_spec.2.1
  refine ⟨_, hY ▸ hF'.1, rfl, ⟨U, hU, by rw [← hY, hUQ, hF'.2]⟩,
    by rw [← hY, hF'.2]; exact hex.exists.choose_spec.2.2.1⟩

private def gl2LowerLeftInv (c : K) : GL (Fin 2) K where
  val := ![![-1, 0], ![c, 1]]
  inv := ![![-1, 0], ![c, 1]]
  val_inv := by
    ext i j
    change (Matrix.of ![![-1, 0], ![c, 1]] * Matrix.of ![![-1, 0], ![c, 1]]) i j =
      (1 : Matrix (Fin 2) (Fin 2) K) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    change (Matrix.of ![![-1, 0], ![c, 1]] * Matrix.of ![![-1, 0], ![c, 1]]) i j =
      (1 : Matrix (Fin 2) (Fin 2) K) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

private lemma coe_gl2LowerLeftInv (c : K) :
    ((gl2LowerLeftInv (K := K) c : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      ![![-1, 0], ![c, 1]] := rfl

private lemma gl2LowerLeftInv_one_eq :
    gl2LowerLeftInv (K := K) 1 =
      upperRightHom (-1 : K) * TauCeti.GL2WeylElement K * upperRightHom (1 : K) := by
  ext i j
  rw [coe_gl2LowerLeftInv, Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, upperRightHom, TauCeti.coe_gl2WeylElement]

private lemma gl2LowerLeftInv_smul_infty [DecidableEq K] (c : K) :
    gl2LowerLeftInv (K := K) c • (OnePoint.infty : OnePoint K) =
      if c = 0 then OnePoint.infty else ((-c⁻¹ : K) : OnePoint K) := by
  have hd_mem : TauCeti.diagGL ![(-1 : Kˣ), (1 : Kˣ)] ∈ TauCeti.GL2Borel K := by
    rw [TauCeti.GL2Borel.mem_iff]
    change (TauCeti.diagGL ![(-1 : Kˣ), (1 : Kˣ)] : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    rw [TauCeti.diagGL_coe]; simp
  have h1 : gl2LowerLeftInv (K := K) c =
      gl2LowerUnitriangular K (-c) * TauCeti.diagGL ![(-1 : Kˣ), (1 : Kˣ)] := by
    ext i j
    rw [coe_gl2LowerLeftInv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      coe_gl2LowerUnitriangular, TauCeti.diagGL_coe]
    fin_cases i <;> fin_cases j <;> simp
  have hd : TauCeti.diagGL ![(-1 : Kˣ), (1 : Kˣ)] • (OnePoint.infty : OnePoint K) =
      OnePoint.infty :=
    OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 hd_mem)
  rw [h1, mul_smul, hd, gl2LowerUnitriangular_smul_infty]
  by_cases hc : c = 0
  · subst hc; simp
  · have hneg : (-c : K) ≠ 0 := neg_ne_zero.2 hc
    simp [hc, hneg]

private lemma gl2BlockEmbedding_gl2LowerLeftInv_mem (k : Fin (n - 1)) (c : K) :
    gl2BlockEmbedding k (gl2LowerLeftInv c) ∈
      leftParabolicLineStab K ⟨k.val + 1, by have := k.isLt; omega⟩ k := by
  let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  rw [mem_leftParabolicLineStab_iff]
  refine ⟨gl2BlockEmbedding_mem_minimalParabolic k (gl2LowerLeftInv c), fun r hri ↦ ?_⟩
  rw [coe_gl2BlockEmbedding]
  have hri' : r.val ≠ k.val + 1 := fun h ↦ hri (Fin.ext h)
  by_cases hr0 : r.val = k.val
  · simp [hr0, coe_gl2LowerLeftInv]
  · simp [hr0, hri', hri]

private lemma gl2_entry_11_ne_zero_of_01_eq_zero {A : GL (Fin 2) K}
    (h01 : (A : Matrix (Fin 2) (Fin 2) K) 0 1 = 0) :
    (A : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
  intro h11
  have hdet := Matrix.isUnit_det_of_left_inverse A.inv_val
  rw [Matrix.det_fin_two] at hdet
  simp [h01, h11] at hdet

private lemma gl2_smul_zero_eq_zero_of_01_eq_zero [DecidableEq K] {A : GL (Fin 2) K}
    (h01 : (A : Matrix (Fin 2) (Fin 2) K) 0 1 = 0) :
    A • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [h01, gl2_entry_11_ne_zero_of_01_eq_zero h01]

/-- Remark `\label{r:exoticmonoid}`(1): the exotic left root $\alpha_{i-1}$ ($i = k + 1$) is never
complex stable for $S_i \cdot \mathcal{F}$, since $\mathrm{Stab}_{P_k}([e_i])$ fixes $[e_i]$
so its $\mathrm{GL}_2$-fiber fixes $0 \in \mathbb{P}^1(K)$. -/
theorem exoticAlphaPred_not_complexStable (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    ¬ HasLeftRootType ⟨k.val + 1, by have := k.isLt; omega⟩ k F .complexStable := by
  classical
  let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  obtain ⟨v, hv⟩ := exists_gl_smul_stdCompleteFlag F
  intro hcs
  obtain ⟨_, htr⟩ := (hasGL2RootType_complexStable_iff_orbit (leftFiberGroup i k v)).1 (hcs v hv)
  obtain ⟨A, hA, h01⟩ := htr 0 1
  obtain ⟨p, hpS, _, rfl⟩ := (mem_leftFiberGroup_iff i k v).1 hA
  have hp01 : (minimalParabolicToGL2 n K k p : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
    rw [minimalParabolicToGL2_apply]
    exact ((mem_leftParabolicLineStab_iff i k).1 hpS).2 ⟨k.val, by have := k.isLt; omega⟩
      (Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val)))
  rw [gl2_smul_zero_eq_zero_of_01_eq_zero hp01] at h01
  exact one_ne_zero (OnePoint.coe_eq_coe.1 h01.symm)

/-- Remark `\label{r:exoticmonoid}`: combinatorial left action by $\alpha_{i-1}$ on $i$-Shareshian
pairs: $(w, u^i) \mapsto (m(s_{i-1}) *_L w, u^i)$. -/
@[expose] noncomputable def exoticAlphaPredAction {n : ℕ} (k : Fin (n - 1))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  (weylLeftMonoid k p.1, p.2)

/-- Definitional unfolding of `exoticAlphaPredAction`. -/
theorem exoticAlphaPredAction_def {n : ℕ} (k : Fin (n - 1))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    exoticAlphaPredAction k p = (weylLeftMonoid k p.1, p.2) := rfl

/-- Remark `\label{r:exoticmonoid}` (Equation `\label{eq:firstSh}`): geometric exotic left
action by $\alpha_{i-1}$ ($i = k + 1$) intertwines $\mathrm{Sh}_i$ with `exoticAlphaPredAction`:
$\mathrm{Sh}_i(m(\alpha_{i-1}) *_L Q) = (m(s_{i-1}) *_L w, u^i)$. -/
theorem shareshianMap_stabExoticLeftMonoidOp [Infinite K] (k : Fin (n - 1))
    (q : MulAction.orbitRel.Quotient (borelLineStab (n := n) K ⟨k.val + 1, by omega⟩)
      (CompleteFlag K n (Fin n → K))) :
    shareshianMap K ⟨k.val + 1, by omega⟩ (stabExoticLeftMonoidOp K k q) =
      exoticAlphaPredAction k (shareshianMap K ⟨k.val + 1, by omega⟩ q) := by
  classical
  let i : Fin n := ⟨k.val + 1, by omega⟩
  let _ := completeFlagZariskiTopology n K
  induction q using Quotient.inductionOn' with | h F =>
  set w := (shareshianMap K i (Quotient.mk'' F)).1
  set u := (shareshianMap K i (Quotient.mk'' F)).2
  have hFB : F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) :=
    shareshianMap_mem_borelOrbit K i F
  obtain ⟨F', hF'Y, hF'eq, ⟨U₀, hU₀, hYU₀⟩, _⟩ := stabExoticLeftMonoidOp_mk_spec k F
  have hY_irred := isIrreducible_leftParabolicLineStab_orbit i k F
  have hS_le_B : borelLineStab K i ≤ TauCeti.upperTriangularGroup (Fin n) K := by
    rw [borelLineStab_def]; exact inf_le_left
  obtain ⟨U₁, hU₁, hPU₁⟩ := borel_left_open_orbit (K := K) k w
  have hY_sub_PB : MulAction.orbit (leftParabolicLineStab K i k) F ⊆
      MulAction.orbit (minimalParabolic n K k)
        (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFB
    have hsP : s.1 ∈ minimalParabolic n K k := ((mem_leftParabolicLineStab_iff i k).1 s.2).1
    refine ⟨⟨s.1 * b.1, mul_mem hsP (upperTriangularGroup_le_minimalParabolic n K k b.2)⟩, ?_⟩
    change (s.1 * b.1) • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) = s.1 • F
    rw [mul_smul, ← Subgroup.smul_def b, hb]
  have hklt : (⟨k.val, by have := k.isLt; omega⟩ : Fin n) < i :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  have hmeet₁ : (MulAction.orbit (leftParabolicLineStab K i k) F ∩ U₁).Nonempty := by
    rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hlt | hgt
    · obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hFB
      let s₀ : GL (Fin n) K := gl2BlockEmbedding k (gl2LowerLeftInv 1)
      have hs₀_mem : s₀ ∈ leftParabolicLineStab K i k :=
        gl2BlockEmbedding_gl2LowerLeftInv_mem k 1
      have hs₀_decomp : ∃ b₁ ∈ TauCeti.upperTriangularGroup (Fin n) K,
          ∃ b₂ ∈ TauCeti.upperTriangularGroup (Fin n) K, s₀ = b₁ * swapGL K k * b₂ := by
        let k₀ : Fin n := ⟨k.val, by have := k.isLt; omega⟩
        have hkk : k₀ < i := Fin.lt_def.2 (Nat.lt_succ_self k.val)
        let b₁ : GL (Fin n) K := gl2BlockEmbedding k (upperRightHom (-1 : K))
        let b₂ : GL (Fin n) K := gl2BlockEmbedding k (upperRightHom (1 : K))
        have hb₁_mem : b₁ ∈ TauCeti.upperTriangularGroup (Fin n) K :=
          (minimalParabolicToGL2_mem_gl2Borel_iff k
            ⟨b₁, gl2BlockEmbedding_mem_minimalParabolic k _⟩).1 (by
              rw [minimalParabolicToGL2_gl2BlockEmbedding, TauCeti.GL2Borel.mem_iff]
              simp [upperRightHom])
        have hb₂_mem : b₂ ∈ TauCeti.upperTriangularGroup (Fin n) K :=
          (minimalParabolicToGL2_mem_gl2Borel_iff k
            ⟨b₂, gl2BlockEmbedding_mem_minimalParabolic k _⟩).1 (by
              rw [minimalParabolicToGL2_gl2BlockEmbedding, TauCeti.GL2Borel.mem_iff]
              simp [upperRightHom])
        have hsw_eq : gl2BlockEmbedding (K := K) k (TauCeti.GL2WeylElement K) = swapGL K k := by
          ext r c
          rw [coe_gl2BlockEmbedding, swapGL_def, TauCeti.permutationGL_coe, Equiv.swap_inv]
          simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Option.mem_def, Option.some.injEq, TauCeti.coe_gl2WeylElement]
          by_cases hr0 : r.val = k.val
          · have hsw : Equiv.swap k₀ i r = i :=
              (congrArg (Equiv.swap k₀ i) (Fin.ext hr0)).trans (Equiv.swap_apply_left k₀ i)
            rw [hsw]
            by_cases hc0 : c.val = k.val
            · simp [hr0, hc0, show i ≠ c from fun h ↦
                absurd (congrArg Fin.val h) (by change k.val + 1 ≠ c.val; omega)]
            · by_cases hc1 : c.val = k.val + 1
              · simp [hr0, hc1, show i = c from Fin.ext (by change k.val + 1 = c.val; omega)]
              · simp [hr0, hc0, hc1, show i ≠ c from fun h ↦ hc1 (congrArg Fin.val h.symm)]
          · by_cases hr1 : r.val = k.val + 1
            · have hsw : Equiv.swap k₀ i r = k₀ :=
                (congrArg (Equiv.swap k₀ i) (Fin.ext hr1)).trans (Equiv.swap_apply_right k₀ i)
              rw [hsw]
              by_cases hc0 : c.val = k.val
              · simp [hr1, hc0, show k₀ = c from Fin.ext (by change k.val = c.val; omega)]
              · by_cases hc1 : c.val = k.val + 1
                · simp [hr1, hc1, show k₀ ≠ c from fun h ↦
                    absurd (congrArg Fin.val h) (by change k.val ≠ c.val; omega)]
                · simp [hr1, hc0, hc1, show k₀ ≠ c from fun h ↦ hc0 (congrArg Fin.val h.symm)]
            · have hsw : Equiv.swap k₀ i r = r := Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ hr0 (congrArg Fin.val h)) (fun h ↦ hr1 (congrArg Fin.val h))
              rw [hsw]
              by_cases hrc : r = c
              · subst hrc; simp [hr0, hr1]
              · simp [hr0, hr1, hrc]
        refine ⟨b₁, hb₁_mem, b₂, hb₂_mem, ?_⟩
        dsimp only [s₀, b₁, b₂]
        rw [gl2LowerLeftInv_one_eq, gl2BlockEmbedding_mul, gl2BlockEmbedding_mul, hsw_eq]
      obtain ⟨b₁, hb₁, b₂, hb₂, hs₀_eq⟩ := hs₀_decomp
      have hsF_in_B : s₀ • F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) := by
        rw [weylLeftMonoid_of_lt hlt, ← hb, Subgroup.smul_def, hs₀_eq]
        obtain ⟨b₃, hb₃⟩ := MulAction.mem_orbit_iff.1
          (swapGL_mul_borel_permFlag_mem_borelOrbit k w hlt (mul_mem hb₂ b.2))
        refine ⟨⟨b₁ * b₃.1, mul_mem hb₁ b₃.2⟩, ?_⟩
        have hb₃' : b₃.1 • (TauCeti.permutationGL (k := K) (simpleSwap k * w) •
            stdCompleteFlag K n) =
            (swapGL K k * (b₂ * b.1)) • (TauCeti.permutationGL (k := K) w •
              stdCompleteFlag K n) :=
          hb₃
        calc ((⟨b₁ * b₃.1, mul_mem hb₁ b₃.2⟩ : TauCeti.upperTriangularGroup (Fin n) K) •
              (TauCeti.permutationGL (k := K) (simpleSwap k * w) • stdCompleteFlag K n))
            = b₁ • (b₃.1 • (TauCeti.permutationGL (k := K) (simpleSwap k * w) •
                stdCompleteFlag K n)) := by
                rw [Subgroup.smul_def, mul_smul]
          _ = b₁ • ((swapGL K k * (b₂ * b.1)) • (TauCeti.permutationGL (k := K) w •
                stdCompleteFlag K n)) := by
                rw [hb₃']
          _ = (b₁ * swapGL K k * b₂) • (b.1 • (TauCeti.permutationGL (k := K) w •
                stdCompleteFlag K n)) := by
                simp only [mul_assoc, mul_smul]
      exact ⟨s₀ • F, ⟨⟨s₀, hs₀_mem⟩, rfl⟩, (hPU₁.symm ▸ hsF_in_B).2⟩
    · rw [weylLeftMonoid_of_gt hgt] at hPU₁
      exact ⟨F, MulAction.mem_orbit_self F, (hPU₁.symm ▸ hFB).2⟩
  obtain ⟨z, hzY, hzU₀, hzU₁⟩ := hY_irred.isPreirreducible U₀ U₁ hU₀ hU₁
    (hYU₀.symm ▸ ⟨F', MulAction.mem_orbit_self F'⟩) hmeet₁
  have hF'w : F' ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) := by
    have hz_B : z ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) :=
      hPU₁ ▸ ⟨hY_sub_PB hzY, hzU₁⟩
    obtain ⟨s, hs⟩ := show z ∈ MulAction.orbit (borelLineStab K i) F' from hYU₀ ▸ ⟨hzY, hzU₀⟩
    exact MulAction.orbit_eq_iff.2 hz_B ▸ MulAction.mem_orbit_symm.1 ⟨⟨s.1, hS_le_B s.2⟩, hs⟩
  have hF'u : (shareshianMap K i (Quotient.mk'' F')).2 = u := by
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.1 hF'Y
    have hsBi : s.1 ∈ shiftedBorel K i := leftParabolicLineStab_pred_le_shiftedBorel k s.2
    have hFBi := shareshianMap_mem_shiftedBorelOrbit K i F
    have hF'Bi := shareshianMap_mem_shiftedBorelOrbit K i F'
    have hsame : TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F')).2 •
        shiftedStdFlag K i ∈ MulAction.orbit (shiftedBorel K i)
        (TauCeti.permutationGL (k := K) u • shiftedStdFlag K i) := by
      have hF'F : F' ∈ MulAction.orbit (shiftedBorel K i) F := ⟨⟨s.1, hsBi⟩, hs⟩
      exact MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.1 hF'Bi)
        (MulAction.mem_orbit_trans hF'F hFBi)
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hsame
    have hb_mem : (b : GL (Fin n) K) ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
      rw [← shiftedBorel_eq_map_conj]; exact b.2
    obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb_mem
    have h1 : (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * (b : GL (Fin n) K) *
        TauCeti.permutationGL (k := K) (iCycle i) = b₀ := by
      rw [← hconj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
    have hact : b₀ • (TauCeti.permutationGL (k := K) ((iCycle i)⁻¹ * u * iCycle i) •
          stdCompleteFlag K n) =
        TauCeti.permutationGL (k := K)
          ((iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' F')).2 * iCycle i) •
          stdCompleteFlag K n := by
      rw [← h1, mul_assoc, mul_smul, mul_smul, map_mul, map_mul, mul_smul, mul_smul,
        ← mul_smul (TauCeti.permutationGL (k := K) (iCycle i)), ← map_mul, mul_inv_cancel,
        map_one, one_smul, ← shiftedStdFlag_def, ← Subgroup.smul_def, hb, shiftedStdFlag_def,
        ← mul_smul, ← mul_smul, map_mul, map_mul, map_inv]
    by_contra hne
    have hne' : (iCycle i)⁻¹ * (shareshianMap K i (Quotient.mk'' F')).2 * iCycle i ≠
        (iCycle i)⁻¹ * u * iCycle i := fun h ↦ hne (mul_left_cancel (mul_right_cancel h))
    exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne')
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ MulAction.mem_orbit_self _)
      (bruhatCell_eq_borel_orbit (K := K) _ ▸ ⟨⟨b₀, hb₀⟩, hact⟩)
  rw [hF'eq]
  change shareshianMap K i (Quotient.mk'' F') = exoticAlphaPredAction k (w, u)
  rw [exoticAlphaPredAction_def]
  refine Prod.ext ?_ hF'u
  have hsame : TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F')).1 •
      stdCompleteFlag K n ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) (weylLeftMonoid k w) • stdCompleteFlag K n) :=
    MulAction.orbit_eq_iff.2 hF'w ▸
      MulAction.mem_orbit_symm.1 (shareshianMap_mem_borelOrbit K i F')
  by_contra hne
  exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne)
    (bruhatCell_eq_borel_orbit (K := K) _ ▸ MulAction.mem_orbit_self _)
    (bruhatCell_eq_borel_orbit (K := K) _ ▸ hsame)

/-- Remark `\label{r:exoticmonoid}`: standardized intertwining of `stabExoticLeftMonoidOp`
with `exoticAlphaPredAction` on `(w, y) = standardizedShareshianMap K i q`. -/
theorem standardizedShareshianMap_stabExoticLeftMonoidOp [Infinite K] (k : Fin (n - 1))
    (q : MulAction.orbitRel.Quotient (borelLineStab K ⟨k.val + 1, by omega⟩)
      (CompleteFlag K n (Fin n → K))) :
    standardizedShareshianMap K ⟨k.val + 1, by omega⟩
        (stabExoticLeftMonoidOp K k q) =
      exoticAlphaPredAction k
        (standardizedShareshianMap K ⟨k.val + 1, by omega⟩ q) := by
  let i : Fin n := ⟨k.val + 1, by omega⟩
  change standardizedShareshianMap K i (stabExoticLeftMonoidOp K k q) =
    exoticAlphaPredAction k (standardizedShareshianMap K i q)
  rw [standardizedShareshianMap_def, standardizedShareshianMap_def,
    shareshianMap_stabExoticLeftMonoidOp, exoticAlphaPredAction_def, exoticAlphaPredAction_def]

private lemma hasLeftRootType_exoticAlphaPred_of_cases [Infinite K] (k : Fin (n - 1))
    (v : GL (Fin n) K) :
    let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    let w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
    (w⁻¹ ⟨k.val, by have := k.isLt; omega⟩ < w⁻¹ i →
      HasLeftRootType i k (v • stdCompleteFlag K n) .noncompactImaginary) ∧
    (w⁻¹ i < w⁻¹ ⟨k.val, by have := k.isLt; omega⟩ →
      HasLeftRootType i k (v • stdCompleteFlag K n) .real ∨
        HasLeftRootType i k (v • stdCompleteFlag K n) .complexUnstable) := by
  classical
  let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  have hHL_iff (t : RootType) : HasLeftRootType i k (v • stdCompleteFlag K n) t ↔
      HasGL2RootType (leftFiberGroup i k v) t :=
    ⟨fun h ↦ h v rfl, fun h _ hv' ↦ leftFiberGroup_congr hv' ▸ h⟩
  let H := leftFiberGroup i k v
  let HB := fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k v⁻¹
  have hH_le_B : H ≤ HB := fun A hA ↦ by
    obtain ⟨p, -, hpB, rfl⟩ := (mem_leftFiberGroup_iff i k v).1 hA
    exact mem_fiberGroup_iff.2 ⟨p, by simpa using hpB, rfl⟩
  have hfix0 : ∀ h ∈ H, h • ((0 : K) : OnePoint K) = (0 : K) := by
    intro A hA
    obtain ⟨p, hpS, _, rfl⟩ := (mem_leftFiberGroup_iff i k v).1 hA
    have hp01 : (minimalParabolicToGL2 n K k p : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
      rw [minimalParabolicToGL2_apply]
      exact ((mem_leftParabolicLineStab_iff i k).1 hpS).2 ⟨k.val, by have := k.isLt; omega⟩
        (Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val)))
    exact gl2_smul_zero_eq_zero_of_01_eq_zero hp01
  have hlift_nz (x : OnePoint K) (hx : x ≠ ((0 : K) : OnePoint K)) :
      ∃ p : minimalParabolic n K k, p.1 ∈ leftParabolicLineStab K i k ∧
        minimalParabolicToGL2 n K k p • (OnePoint.infty : OnePoint K) = x := by
    induction x using OnePoint.rec with
    | infty => exact ⟨1, one_mem _, by simp⟩
    | coe c =>
      have hc0 : c ≠ 0 := fun h ↦ hx (h ▸ rfl)
      let p : minimalParabolic n K k :=
        ⟨gl2BlockEmbedding k (gl2LowerLeftInv (-c⁻¹)),
          gl2BlockEmbedding_mem_minimalParabolic k (gl2LowerLeftInv (-c⁻¹))⟩
      refine ⟨p, gl2BlockEmbedding_gl2LowerLeftInv_mem k (-c⁻¹), ?_⟩
      dsimp only [p]
      have hneg : (-c⁻¹ : K) ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc0)
      rw [minimalParabolicToGL2_gl2BlockEmbedding, gl2LowerLeftInv_smul_infty]
      split_ifs with h0
      · exact absurd h0 hneg
      · simp
  have horb_nz (x y' : OnePoint K) (hx : x ≠ ((0 : K) : OnePoint K))
      (hy : y' ≠ ((0 : K) : OnePoint K)) :
      (Quotient.mk'' x : MulAction.orbitRel.Quotient HB (OnePoint K)) = Quotient.mk'' y' →
      (Quotient.mk'' x : MulAction.orbitRel.Quotient H (OnePoint K)) = Quotient.mk'' y' := by
    intro hB
    obtain ⟨p₁, hp₁, rfl⟩ := hlift_nz x hx
    obtain ⟨p₂, hp₂, rfl⟩ := hlift_nz y' hy
    rw [← same_orbit_leftParabolicFiber_iff i k v p₁ p₂ hp₁ hp₂]
    rw [← same_orbit_parabolicFiber_iff (TauCeti.upperTriangularGroup (Fin n) K) k v⁻¹ p₁ p₂]
      at hB
    have hinvB (g₁ g₂ : GL (Fin n) K) :
        (Quotient.mk'' (g₁ • stdCompleteFlag K n) :
          MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
        Quotient.mk'' (g₂ • stdCompleteFlag K n) ↔
        (Quotient.mk'' (g₁⁻¹ • stdCompleteFlag K n) :
          MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
        Quotient.mk'' (g₂⁻¹ • stdCompleteFlag K n) := by
      have hiff (a b : GL (Fin n) K) :
          (Quotient.mk'' (a • stdCompleteFlag K n) :
            MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
          Quotient.mk'' (b • stdCompleteFlag K n) ↔
          ∃ c₁ ∈ TauCeti.upperTriangularGroup (Fin n) K,
            ∃ c₂ ∈ TauCeti.upperTriangularGroup (Fin n) K, a = c₁ * b * c₂ := by
        constructor
        · intro h; obtain ⟨c₁, hc₁⟩ := Quotient.exact' h
          change c₁.1 • (b • stdCompleteFlag K n) = a • stdCompleteFlag K n at hc₁
          have hc₂ : (c₁.1 * b)⁻¹ * a ∈ TauCeti.upperTriangularGroup (Fin n) K := by
            have hmem : (c₁.1 * b)⁻¹ * a ∈
                MulAction.stabilizer (GL (Fin n) K) (stdCompleteFlag K n) := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, ← hc₁, ← mul_smul c₁.1, inv_smul_smul]
            rwa [stabilizer_stdCompleteFlag K n] at hmem
          exact ⟨c₁.1, c₁.2, _, hc₂, by group⟩
        · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩
          have hc₂fix : c₂ • stdCompleteFlag K n = stdCompleteFlag K n :=
            MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hc₂)
          exact Quotient.sound' ⟨⟨c₁, hc₁⟩,
            by dsimp only; rw [Subgroup.smul_def, mul_smul, mul_smul, hc₂fix]⟩
      rw [hiff, hiff]
      exact ⟨fun ⟨c₁, hc₁, c₂, hc₂, h⟩ ↦ ⟨c₂⁻¹, inv_mem hc₂, c₁⁻¹, inv_mem hc₁,
          by rw [h, _root_.mul_inv_rev, _root_.mul_inv_rev]; group⟩,
        fun ⟨c₁, hc₁, c₂, hc₂, h⟩ ↦ ⟨c₂⁻¹, inv_mem hc₂, c₁⁻¹, inv_mem hc₁,
          by rw [← inv_inv g₁, h, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]; group⟩⟩
    have hB_mem : p₁.1⁻¹ • (v • stdCompleteFlag K n) ∈
        MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (p₂.1⁻¹ • (v • stdCompleteFlag K n)) := by
      have hB' : (Quotient.mk'' ((v⁻¹ * p₁.1)⁻¹ • stdCompleteFlag K n) :
          MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _) =
          Quotient.mk'' ((v⁻¹ * p₂.1)⁻¹ • stdCompleteFlag K n) := by
        rw [← hinvB]
        simpa [← mul_smul] using hB
      have hB_mem' : ((v⁻¹ * p₁.1)⁻¹ • stdCompleteFlag K n) ∈
          MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
            ((v⁻¹ * p₂.1)⁻¹ • stdCompleteFlag K n) := Quotient.exact' hB'
      simpa [_root_.mul_inv_rev, inv_inv, ← mul_smul] using hB_mem'
    have hBi_mem : p₁.1⁻¹ • (v • stdCompleteFlag K n) ∈
        MulAction.orbit (shiftedBorel K i) (p₂.1⁻¹ • (v • stdCompleteFlag K n)) := by
      refine ⟨⟨p₁.1⁻¹ * p₂.1, mul_mem (inv_mem (leftParabolicLineStab_pred_le_shiftedBorel k hp₁))
        (leftParabolicLineStab_pred_le_shiftedBorel k hp₂)⟩, ?_⟩
      change (p₁.1⁻¹ * p₂.1) • (p₂.1⁻¹ • (v • stdCompleteFlag K n)) =
        p₁.1⁻¹ • (v • stdCompleteFlag K n)
      rw [mul_smul, smul_inv_smul]
    refine Quotient.sound'
      (show p₁.1⁻¹ • (v • stdCompleteFlag K n) ∈
        MulAction.orbit (borelLineStab K i) (p₂.1⁻¹ • (v • stdCompleteFlag K n)) from ?_)
    rw [stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit]
    exact ⟨hB_mem, hBi_mem⟩
  have hHB_rt : (w⁻¹ ⟨k.val, by have := k.isLt; omega⟩ < w⁻¹ i →
        HasGL2RootType HB .complexStable) ∧
      (w⁻¹ i < w⁻¹ ⟨k.val, by have := k.isLt; omega⟩ →
        HasGL2RootType HB .complexUnstable) := by
    obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1
      (shareshianMap_mem_borelOrbit K i (v • stdCompleteFlag K n))
    have hc : (b.1 * TauCeti.permutationGL (k := K) w)⁻¹ * v ∈
        TauCeti.upperTriangularGroup (Fin n) K := by
      have hb' : b.1 • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) =
          v • stdCompleteFlag K n := hb
      have hmem : (b.1 * TauCeti.permutationGL (k := K) w)⁻¹ * v ∈
          MulAction.stabilizer (GL (Fin n) K) (stdCompleteFlag K n) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hb', ← mul_smul b.1, inv_smul_smul]
      rwa [stabilizer_stdCompleteFlag K n] at hmem
    set c := (b.1 * TauCeti.permutationGL (k := K) w)⁻¹ * v
    have hvinv : v⁻¹ • stdCompleteFlag K n = c⁻¹ • (TauCeti.permutationGL (k := K) w⁻¹ •
        stdCompleteFlag K n) := by
      have hvinv_eq : v⁻¹ = c⁻¹ * TauCeti.permutationGL (k := K) w⁻¹ * b.1⁻¹ := by
        have h1 : v = b.1 * TauCeti.permutationGL (k := K) w * c := by dsimp only [c]; group
        rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev, map_inv]; group
      have hb_fix : b.1⁻¹ • stdCompleteFlag K n = stdCompleteFlag K n :=
        MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ inv_mem b.2)
      rw [hvinv_eq, mul_smul (c⁻¹ * TauCeti.permutationGL (k := K) w⁻¹) b.1⁻¹, hb_fix, mul_smul]
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hrt := (borel_hasRootType_complexStable_iff (K := K) w⁻¹ k).2 hlt
      have hrt' := (hasRootType_orbit_invariant (inv_mem hc) .complexStable).2 hrt
      rw [← hvinv] at hrt'; exact hrt' v⁻¹ rfl
    · have hrt := (borel_hasRootType_complexUnstable_iff (K := K) w⁻¹ k).2 hgt
      have hrt' := (hasRootType_orbit_invariant (inv_mem hc) .complexUnstable).2 hrt
      rw [← hvinv] at hrt'; exact hrt' v⁻¹ rfl
  refine ⟨fun hlt ↦ (hHL_iff .noncompactImaginary).2 ?_, fun hgt ↦ ?_⟩
  · obtain ⟨hB_sub, hB_tr⟩ := (hasGL2RootType_complexStable_iff_orbit HB).1 (hHB_rt.1 hlt)
    refine (hasGL2RootType_noncompactImaginary_iff_orbit H).2
      ⟨hH_le_B.trans hB_sub, 0, hfix0, fun x y hx hy ↦ ?_⟩
    obtain ⟨a, ha, hax⟩ := hB_tr y x
    obtain ⟨h, hh⟩ := Quotient.exact' (horb_nz (x : OnePoint K) (y : OnePoint K)
      (fun h ↦ hx (OnePoint.coe_eq_coe.1 h)) (fun h ↦ hy (OnePoint.coe_eq_coe.1 h))
      (Quotient.sound' ⟨⟨a, ha⟩, hax⟩))
    exact ⟨h.1⁻¹, inv_mem h.2, by simpa [Subgroup.smul_def] using congrArg (h.1⁻¹ • ·) hh.symm⟩
  · obtain ⟨p, hpfix, hptr⟩ := (hasGL2RootType_complexUnstable_iff_orbit HB).1 (hHB_rt.2 hgt)
    by_cases hp0 : p = 0
    · right; subst hp0
      rw [hHL_iff .complexUnstable]
      refine (hasGL2RootType_complexUnstable_iff_orbit H).2 ⟨0, hfix0, fun x y hx hy ↦ ?_⟩
      obtain ⟨a, ha, hax⟩ := hptr y x hy hx
      obtain ⟨h, hh⟩ := Quotient.exact' (horb_nz x y hx hy (Quotient.sound' ⟨⟨a, ha⟩, hax⟩))
      exact ⟨h.1⁻¹, inv_mem h.2, by simpa [Subgroup.smul_def] using congrArg (h.1⁻¹ • ·) hh.symm⟩
    · left
      rw [hHL_iff .real]
      have hpne : ((0 : K) : OnePoint K) ≠ (p : OnePoint K) :=
        fun h ↦ hp0 (OnePoint.coe_eq_coe.1 h.symm)
      have hfixp : ∀ h ∈ H, h • (p : OnePoint K) = (p : OnePoint K) :=
        fun h hh ↦ hpfix h (hH_le_B hh)
      have htr : ∀ x y : OnePoint K, x ≠ ((0 : K) : OnePoint K) → x ≠ (p : OnePoint K) →
          y ≠ ((0 : K) : OnePoint K) → y ≠ (p : OnePoint K) → ∃ h ∈ H, h • x = y := by
        intro x y hx0 hxp hy0 hyp
        obtain ⟨a, ha, hax⟩ := hptr y x hyp hxp
        obtain ⟨h, hh⟩ := Quotient.exact' (horb_nz x y hx0 hy0 (Quotient.sound' ⟨⟨a, ha⟩, hax⟩))
        exact ⟨h.1⁻¹, inv_mem h.2, by simpa [Subgroup.smul_def] using congrArg (h.1⁻¹ • ·) hh.symm⟩
      refine (hasGL2RootType_real_iff_orbit H).2 ⟨fun hHB ↦ ?_, ((0 : K) : OnePoint K),
        (p : OnePoint K), hpne,
        fun h hh ↦ ⟨Or.inl (hfix0 h hh), Or.inr (hfixp h hh)⟩,
        fun x y hx0 hxp hy0 hyp ↦ let ⟨h, hh, hxy⟩ := htr x y hx0 hxp hy0 hyp
          ⟨h, hh, hfix0 h hh, hfixp h hh, hxy⟩⟩
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({(0 : K), p} : Finset K)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      obtain ⟨h, hh, hinf⟩ := htr OnePoint.infty (c : OnePoint K) (by simp) (by simp)
        (fun h ↦ hc.1 (OnePoint.coe_eq_coe.1 h)) (fun h ↦ hc.2 (OnePoint.coe_eq_coe.1 h))
      rw [OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 (hHB hh))] at hinf
      exact OnePoint.infty_ne_coe c hinf

/-- Remark `\label{r:exoticmonoid}`(2): for $i = k + 1$, the exotic left root $\alpha_{i-1}$ is
noncompact imaginary for $S_i \cdot \mathcal{F}$ iff $w^{-1}(i - 1) < w^{-1}(i)$. -/
theorem exoticAlphaPred_hasLeftRootType_noncompactImaginary_iff [Infinite K] (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    let w := (shareshianMap K i (Quotient.mk'' F)).1
    HasLeftRootType i k F .noncompactImaginary ↔
      w⁻¹ ⟨k.val, by have := k.isLt; omega⟩ < w⁻¹ i := by
  classical
  let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  have hcases := hasLeftRootType_exoticAlphaPred_of_cases (K := K) k v
  refine ⟨fun h ↦ ?_, hcases.1⟩
  have hklt : (⟨k.val, by have := k.isLt; omega⟩ : Fin n) < i :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hlt | hgt
  · exact hlt
  · have h0 := h v rfl
    rcases hcases.2 hgt with hr | hcu
    · exact absurd (hasGL2RootType_disjoint h0 (hr v rfl)) (by decide)
    · exact absurd (hasGL2RootType_disjoint h0 (hcu v rfl)) (by decide)

/-- Remark `\label{r:exoticmonoid}`(2): for $i = k + 1$, the exotic left root $\alpha_{i-1}$ is
real or complex unstable for $S_i \cdot \mathcal{F}$ iff $w^{-1}(i) < w^{-1}(i - 1)$. -/
theorem exoticAlphaPred_hasLeftRootType_real_or_complexUnstable_iff [Infinite K] (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    let w := (shareshianMap K i (Quotient.mk'' F)).1
    (HasLeftRootType i k F .real ∨ HasLeftRootType i k F .complexUnstable) ↔
      w⁻¹ i < w⁻¹ ⟨k.val, by have := k.isLt; omega⟩ := by
  classical
  let i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  set w := (shareshianMap K i (Quotient.mk'' (v • stdCompleteFlag K n))).1
  have hcases := hasLeftRootType_exoticAlphaPred_of_cases (K := K) k v
  refine ⟨fun h ↦ ?_, hcases.2⟩
  have hklt : (⟨k.val, by have := k.isLt; omega⟩ : Fin n) < i :=
    Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (w⁻¹.injective.ne hklt.ne) with hlt | hgt
  · have hnc := (hcases.1 hlt) v rfl
    rcases h with hr | hcu
    · exact absurd (hasGL2RootType_disjoint (hr v rfl) hnc) (by decide)
    · exact absurd (hasGL2RootType_disjoint (hcu v rfl) hnc) (by decide)
  · exact hgt

/-- Inserting $k$ into $\Delta$ (when $\max(\Delta) = k + 1$ and $k \notin \Delta$) satisfies
$\tau_{\Delta \cup \{k\}} \cdot s_k = \tau_\Delta$. -/
private lemma deltaCycle_insert_pred_mul_swap (k : Fin (n - 1)) (Δ : Finset (Fin n))
    (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n))
    (hk₀_not : (⟨k.val, by have := k.isLt; omega⟩ : Fin n) ∉ Δ)
    (hΔ' : (insert (⟨k.val, by have := k.isLt; omega⟩ : Fin n) Δ).Nonempty)
    (hmax' : (insert (⟨k.val, by have := k.isLt; omega⟩ : Fin n) Δ).max' hΔ' =
      (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n)) :
    deltaCycle (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n)
      (insert (⟨k.val, by have := k.isLt; omega⟩ : Fin n) Δ) hΔ' hmax' * simpleSwap k =
      deltaCycle (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n) Δ hΔ hmax := by
  set i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  set k₀ : Fin n := ⟨k.val, by have := k.isLt; omega⟩
  have hlt_ki : k₀ < i := Fin.lt_def.2 (Nat.lt_succ_self k.val)
  set Δ' : Finset (Fin n) := insert k₀ Δ
  have hiΔ : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ
  have hlt_of_ne_i {x : Fin n} (hx : x ∈ Δ) (hxi : x ≠ i) : x < k₀ := by
    have hle : x ≤ i := hmax ▸ Finset.le_max' Δ x hx
    have hlt1 : x < i := lt_of_le_of_ne hle hxi
    have hne0 : x ≠ k₀ := fun h ↦ hk₀_not (h ▸ hx)
    have hxv1 : x.val < k.val + 1 := hlt1
    have hxv2 : x.val ≠ k.val := fun h ↦ hne0 (Fin.ext h)
    exact Fin.lt_def.2 (by dsimp [k₀]; omega)
  have hfilt_eq (x : Fin n) (hx : x ≤ k₀) : Δ'.filter (· < x) = Δ.filter (· < x) := by
    ext y; simp only [Finset.mem_filter, Δ', Finset.mem_insert]
    exact ⟨fun ⟨hy, hyx⟩ ↦ ⟨hy.resolve_left (fun h ↦ not_le_of_gt hyx (h ▸ hx)), hyx⟩,
      fun ⟨hy, hyx⟩ ↦ ⟨Or.inr hy, hyx⟩⟩
  have hmax'_congr {S₁ S₂ : Finset (Fin n)} {h₁ : S₁.Nonempty} {h₂ : S₂.Nonempty}
      (heq : S₁ = S₂) : S₁.max' h₁ = S₂.max' h₂ :=
    (Finset.max'_eq_iff S₁ h₁ _).2 ⟨heq ▸ Finset.max'_mem S₂ h₂,
      fun y hy ↦ Finset.le_max' S₂ y (heq ▸ hy)⟩
  refine Equiv.ext fun x ↦ ?_
  rw [Equiv.Perm.mul_apply]
  by_cases hxi : x = i
  · subst hxi
    have hsw : simpleSwap k i = k₀ := Equiv.swap_apply_right _ _
    rw [hsw]
    have hfilt : Δ'.filter (· < k₀) = Δ.filter (· < i) := by
      ext y; simp only [Finset.mem_filter, Δ', Finset.mem_insert]
      refine ⟨fun ⟨hy, hyk⟩ ↦ ⟨hy.resolve_left (ne_of_lt hyk), lt_trans hyk hlt_ki⟩,
        fun ⟨hy, hyi⟩ ↦ ⟨Or.inr hy, hlt_of_ne_i hy (ne_of_lt hyi)⟩⟩
    by_cases himin : i = Δ.min' hΔ
    · have hkmin : k₀ = Δ'.min' hΔ' := by
        refine le_antisymm ?_ (Finset.min'_le Δ' k₀ (Finset.mem_insert_self k₀ Δ))
        refine Finset.le_min' Δ' hΔ' k₀ fun y hy ↦ ?_
        rcases Finset.mem_insert.1 hy with rfl | hyΔ
        · exact le_rfl
        · have hiy : i ≤ y := himin ▸ Finset.min'_le Δ y hyΔ
          exact le_trans hlt_ki.le hiy
      have lhs_eq : deltaCycle i Δ' hΔ' hmax' k₀ = i :=
        (congrArg (deltaCycle i Δ' hΔ' hmax') hkmin).trans (deltaCycle_apply_min (hmax := hmax'))
      have rhs_eq : deltaCycle i Δ hΔ hmax i = i :=
        (congrArg (deltaCycle i Δ hΔ hmax) himin).trans (deltaCycle_apply_min (hmax := hmax))
      exact lhs_eq.trans rhs_eq.symm
    · have hmin_lt : Δ.min' hΔ < k₀ :=
        hlt_of_ne_i (Finset.min'_mem Δ hΔ) (Ne.symm himin)
      have hk_ne_min : k₀ ≠ Δ'.min' hΔ' :=
        (lt_of_le_of_lt (Finset.min'_le Δ' (Δ.min' hΔ)
          (Finset.mem_insert_of_mem (Finset.min'_mem Δ hΔ))) hmin_lt).ne'
      rw [deltaCycle_apply_next (hmax := hmax') (Finset.mem_insert_self k₀ Δ) hk_ne_min,
        deltaCycle_apply_next (hmax := hmax) hiΔ himin]
      exact hmax'_congr hfilt
  · by_cases hxk : x = k₀
    · subst hxk
      have hsw : simpleSwap k k₀ = i := Equiv.swap_apply_left _ _
      rw [hsw, deltaCycle_apply_of_notMem hk₀_not]
      have hi_ne_min' : i ≠ Δ'.min' hΔ' :=
        (lt_of_le_of_lt (Finset.min'_le Δ' k₀ (Finset.mem_insert_self k₀ Δ)) hlt_ki).ne'
      rw [deltaCycle_apply_next (hmax := hmax') (Finset.mem_insert_of_mem hiΔ) hi_ne_min']
      exact (Finset.max'_eq_iff _ _ _).2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_insert_self k₀ Δ, hlt_ki⟩, fun y hy ↦ by
          obtain ⟨hyΔ', hyi⟩ := Finset.mem_filter.1 hy
          rcases Finset.mem_insert.1 hyΔ' with rfl | hyΔ
          · exact le_rfl
          · exact (hlt_of_ne_i hyΔ (ne_of_lt hyi)).le⟩
    · have hsw : simpleSwap k x = x := Equiv.swap_apply_of_ne_of_ne hxk hxi
      rw [hsw]
      by_cases hxΔ : x ∈ Δ
      · have hxlt : x < k₀ := hlt_of_ne_i hxΔ hxi
        have hfx := hfilt_eq x hxlt.le
        have hmin_eq : Δ'.min' hΔ' = Δ.min' hΔ := by
          refine le_antisymm (Finset.min'_le Δ' (Δ.min' hΔ)
            (Finset.mem_insert_of_mem (Finset.min'_mem Δ hΔ))) ?_
          refine Finset.le_min' Δ' hΔ' (Δ.min' hΔ) fun y hy ↦ ?_
          rcases Finset.mem_insert.1 hy with rfl | hyΔ
          · exact le_trans (Finset.min'_le Δ x hxΔ) hxlt.le
          · exact Finset.min'_le Δ y hyΔ
        by_cases hxmin : x = Δ.min' hΔ
        · have hxmin' : x = Δ'.min' hΔ' := hxmin.trans hmin_eq.symm
          have lhs_eq : deltaCycle i Δ' hΔ' hmax' x = i := by
            rw [hxmin']; exact deltaCycle_apply_min (hmax := hmax')
          have rhs_eq : deltaCycle i Δ hΔ hmax x = i := by
            rw [hxmin]; exact deltaCycle_apply_min (hmax := hmax)
          exact lhs_eq.trans rhs_eq.symm
        · have hxmin' : x ≠ Δ'.min' hΔ' := fun h ↦ hxmin (h.trans hmin_eq)
          rw [deltaCycle_apply_next (hmax := hmax') (Finset.mem_insert_of_mem hxΔ) hxmin',
            deltaCycle_apply_next (hmax := hmax) hxΔ hxmin]
          exact hmax'_congr hfx
      · have hxΔ' : x ∉ Δ' := fun h ↦ (Finset.mem_insert.1 h).elim hxk hxΔ
        rw [deltaCycle_apply_of_notMem hxΔ', deltaCycle_apply_of_notMem hxΔ]

/-- Remark `\label{r:exoticmonoid}` (Equation `\label{eq:firstSh}`): the exotic left action by
$\alpha_{i-1}$ preserves $i$-Shareshian pairs. -/
theorem isShareshianPair_exoticAlphaPredAction (k : Fin (n - 1)) {w u : Equiv.Perm (Fin n)}
    (h : IsShareshianPair ⟨k.val + 1, by omega⟩ w u) :
    IsShareshianPair ⟨k.val + 1, by omega⟩ (exoticAlphaPredAction k (w, u)).1
      (exoticAlphaPredAction k (w, u)).2 := by
  set i : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  set k₀ : Fin n := ⟨k.val, by have := k.isLt; omega⟩
  have hlt_ki : k₀ < i := Fin.lt_def.2 (Nat.lt_succ_self k.val)
  rcases lt_or_gt_of_ne (w⁻¹.injective.ne hlt_ki.ne) with hlt | hgt
  · dsimp only [exoticAlphaPredAction]
    rw [weylLeftMonoid_of_lt hlt]
    obtain ⟨Δ, hΔ, hmax, hu, hanti⟩ := (isShareshianPair_iff i w u).1 h
    have hiΔ : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ
    have hk₀_not : k₀ ∉ Δ := fun hk₀Δ ↦ lt_asymm hlt (hanti hk₀Δ hiΔ hlt_ki)
    set Δ' : Finset (Fin n) := insert k₀ Δ
    have hΔ' : Δ'.Nonempty := ⟨i, Finset.mem_insert_of_mem hiΔ⟩
    have hmax' : Δ'.max' hΔ' = i :=
      (Finset.max'_eq_iff Δ' hΔ' i).2 ⟨Finset.mem_insert_of_mem hiΔ, fun x hx ↦
        (Finset.mem_insert.1 hx).elim (fun h ↦ h ▸ hlt_ki.le) (fun h ↦ hmax ▸ Finset.le_max' Δ x h)⟩
    have hanti' : StrictAntiOn (⇑(simpleSwap k * w)⁻¹) (Δ' : Set (Fin n)) := by
      intro a ha b hb hab
      change w⁻¹ (simpleSwap k b) < w⁻¹ (simpleSwap k a)
      have ha' := Finset.mem_insert.1 ha; have hb' := Finset.mem_insert.1 hb
      have hne_i (x : Fin n) (hx : x ∈ Δ) (hxi : x ≠ i) : x < k₀ := by
        have hle : x ≤ i := hmax ▸ Finset.le_max' Δ x hx
        have hlt1 : x < i := lt_of_le_of_ne hle hxi
        have hne0 : x ≠ k₀ := fun h ↦ hk₀_not (h ▸ hx)
        have hxv1 : x.val < k.val + 1 := hlt1
        have hxv2 : x.val ≠ k.val := fun h ↦ hne0 (Fin.ext h)
        exact Fin.lt_def.2 (by dsimp [k₀]; omega)
      rcases ha' with rfl | haΔ <;> rcases hb' with rfl | hbΔ
      · exact (lt_irrefl _ hab).elim
      · have hbi : b = i := by
          have hle : b ≤ i := hmax ▸ Finset.le_max' Δ b hbΔ
          have hbv1 : k.val < b.val := hab
          have hbv2 : b.val ≤ k.val + 1 := hle
          exact Fin.ext (by dsimp [i]; omega)
        subst hbi
        have hswb : simpleSwap k i = k₀ := Equiv.swap_apply_right _ _
        have hswa : simpleSwap k k₀ = i := Equiv.swap_apply_left _ _
        rw [hswb, hswa]; exact hlt
      · have hai : a ≠ i := (lt_trans hab hlt_ki).ne
        have hswb : simpleSwap k k₀ = i := Equiv.swap_apply_left _ _
        have hswa : simpleSwap k a = a := Equiv.swap_apply_of_ne_of_ne hab.ne hai
        rw [hswb, hswa]
        exact hanti haΔ hiΔ (lt_trans hab hlt_ki)
      · by_cases hbi : b = i
        · subst hbi
          have hai : a ≠ i := hab.ne
          have ha_lt : a < k₀ := hne_i a haΔ hai
          have hswb : simpleSwap k i = k₀ := Equiv.swap_apply_right _ _
          have hswa : simpleSwap k a = a := Equiv.swap_apply_of_ne_of_ne ha_lt.ne hai
          rw [hswb, hswa]
          exact lt_trans hlt (hanti haΔ hiΔ hab)
        · have hb_lt : b < k₀ := hne_i b hbΔ hbi
          have ha_lt : a < k₀ := lt_trans hab hb_lt
          have hswb : simpleSwap k b = b := Equiv.swap_apply_of_ne_of_ne hb_lt.ne hbi
          have hswa : simpleSwap k a = a :=
            Equiv.swap_apply_of_ne_of_ne ha_lt.ne (lt_trans ha_lt hlt_ki).ne
          rw [hswb, hswa]
          exact hanti haΔ hbΔ hab
    have hcycle : deltaCycle i Δ' hΔ' hmax' * simpleSwap k = deltaCycle i Δ hΔ hmax :=
      deltaCycle_insert_pred_mul_swap k Δ hΔ hmax hk₀_not hΔ' hmax'
    refine (isShareshianPair_iff i (simpleSwap k * w) u).2 ⟨Δ', hΔ', hmax', ?_, hanti'⟩
    rw [hu, ← hcycle]; group
  · dsimp only [exoticAlphaPredAction]; rw [weylLeftMonoid_of_gt hgt]; exact h

/-- Remark `\label{r:exoticmonoid}` & Example `\label{ex:S2orbits}`: combinatorial left action by
$\alpha_1^i$ on standardized $i$-Shareshian pairs $(w, y) \mapsto (w, m(s_0) *_L y)$ (for $n \ge 2$,
with $0$-based $s_0$ corresponding to $s_1$ in one-based notation). -/
@[expose] noncomputable def standardizedExoticAlphaIAction {m : ℕ}
    (p : Equiv.Perm (Fin (m + 2)) × Equiv.Perm (Fin (m + 2))) :
    Equiv.Perm (Fin (m + 2)) × Equiv.Perm (Fin (m + 2)) :=
  (p.1, weylLeftMonoid (0 : Fin (m + 1)) p.2)

/-- Definitional unfolding of `standardizedExoticAlphaIAction`. -/
theorem standardizedExoticAlphaIAction_def {m : ℕ}
    (p : Equiv.Perm (Fin (m + 2)) × Equiv.Perm (Fin (m + 2))) :
    standardizedExoticAlphaIAction p = (p.1, weylLeftMonoid (0 : Fin (m + 1)) p.2) := rfl

/-- Remark `\label{r:exoticmonoid}`: the exotic left action by $\alpha_{i-1}$ on standardized
$i$-Shareshian pairs $(w, y) \mapsto (m(s_{i-1}) *_L w, y)$ preserves standardized pairs. -/
theorem isStandardizedShareshianPair_exoticAlphaPred (k : Fin (n - 1)) {w y : Equiv.Perm (Fin n)}
    (h : IsStandardizedShareshianPair ⟨k.val + 1, by omega⟩ w y) :
    IsStandardizedShareshianPair ⟨k.val + 1, by omega⟩ (weylLeftMonoid k w) y := by
  rw [isStandardizedShareshianPair_iff_isShareshianPair] at h ⊢
  exact isShareshianPair_exoticAlphaPredAction k h

private lemma swap_max_zero_mul_deltaCycle {m : ℕ} (i : Fin (m + 2)) (hi : 0 < i.val)
    (Δ : Finset (Fin (m + 2))) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i)
    (h0_not : (0 : Fin (m + 2)) ∉ Δ)
    (hΔ' : (insert (0 : Fin (m + 2)) Δ).Nonempty)
    (hmax' : (insert (0 : Fin (m + 2)) Δ).max' hΔ' = i) :
    Equiv.swap i 0 * deltaCycle i Δ hΔ hmax = deltaCycle i (insert 0 Δ) hΔ' hmax' := by
  have hi0 : i ≠ 0 := Fin.ne_of_gt (Fin.lt_def.2 hi)
  have hiΔ : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ
  set Δ' : Finset (Fin (m + 2)) := insert 0 Δ
  have hmin' : Δ'.min' hΔ' = 0 :=
    le_antisymm (Finset.min'_le Δ' 0 (Finset.mem_insert_self 0 Δ)) (Fin.zero_le _)
  refine Equiv.ext fun x ↦ ?_
  rw [Equiv.Perm.mul_apply]
  by_cases hx0 : x = 0
  · subst hx0
    rw [deltaCycle_apply_of_notMem h0_not, Equiv.swap_apply_right]
    symm
    change deltaCycle i Δ' hΔ' hmax' 0 = i
    rw [← hmin']
    exact deltaCycle_apply_min (hmax := hmax')
  · by_cases hxΔ : x ∈ Δ
    · have hne0 : x ≠ Δ'.min' hΔ' := fun h ↦ hx0 (h.trans hmin')
      have hfilt : Δ'.filter (· < x) = insert 0 (Δ.filter (· < x)) := by
        ext y; simp only [Finset.mem_filter, Δ', Finset.mem_insert]
        exact ⟨fun ⟨hy, hyx⟩ ↦ hy.elim Or.inl fun hyΔ ↦ Or.inr ⟨hyΔ, hyx⟩,
          fun h ↦ h.elim (fun hy0 ↦ ⟨Or.inl hy0, hy0 ▸ Fin.pos_of_ne_zero hx0⟩)
            fun ⟨hyΔ, hyx⟩ ↦ ⟨Or.inr hyΔ, hyx⟩⟩
      rw [deltaCycle_apply_next (hmax := hmax') (Finset.mem_insert_of_mem hxΔ) hne0]
      by_cases hxmin : x = Δ.min' hΔ
      · have h0eq : (Δ'.filter (· < x)).max'
            ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self 0 Δ, Fin.pos_of_ne_zero hx0⟩⟩ = 0 := by
          refine le_antisymm ?_ (Fin.zero_le _)
          refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          rw [hfilt, Finset.mem_insert] at hy
          rcases hy with rfl | hy'
          · exact le_rfl
          · exact (not_lt_of_ge (hxmin ▸ Finset.min'_le Δ y (Finset.mem_filter.1 hy').1)
              (Finset.mem_filter.1 hy').2).elim
        have hx' : deltaCycle i Δ hΔ hmax x = i := by
          rw [hxmin]; exact deltaCycle_apply_min (hmax := hmax)
        rw [h0eq, hx', Equiv.swap_apply_left]
      · have hprev_ne0 : (Δ.filter (· < x)).max' ⟨Δ.min' hΔ, Finset.mem_filter.2
            ⟨Finset.min'_mem Δ hΔ, lt_of_le_of_ne (Finset.min'_le Δ x hxΔ) (Ne.symm hxmin)⟩⟩ ≠ 0 :=
          fun h ↦ h0_not (h ▸ (Finset.mem_filter.1 (Finset.max'_mem (Δ.filter (· < x)) _)).1)
        have hprev_nei : (Δ.filter (· < x)).max' ⟨Δ.min' hΔ, Finset.mem_filter.2
            ⟨Finset.min'_mem Δ hΔ, lt_of_le_of_ne (Finset.min'_le Δ x hxΔ) (Ne.symm hxmin)⟩⟩ ≠ i :=
          (lt_of_lt_of_le (Finset.mem_filter.1 (Finset.max'_mem (Δ.filter (· < x)) _)).2
            (hmax ▸ Finset.le_max' Δ x hxΔ)).ne
        rw [deltaCycle_apply_next (hmax := hmax) hxΔ hxmin,
          Equiv.swap_apply_of_ne_of_ne hprev_nei hprev_ne0]
        symm
        refine (Finset.max'_eq_iff (Δ'.filter (· < x)) _ _).2 ⟨?_, fun y hy ↦ ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
            (Finset.mem_filter.1 (Finset.max'_mem (Δ.filter (· < x)) _)).1,
            (Finset.mem_filter.1 (Finset.max'_mem (Δ.filter (· < x)) _)).2⟩
        · obtain ⟨hyΔ', hyx⟩ := Finset.mem_filter.1 hy
          rcases Finset.mem_insert.1 hyΔ' with rfl | hyΔ
          · exact Fin.zero_le _
          · exact Finset.le_max' (Δ.filter (· < x)) y (Finset.mem_filter.2 ⟨hyΔ, hyx⟩)
    · have hxΔ' : x ∉ Δ' := fun h ↦ (Finset.mem_insert.1 h).elim hx0 hxΔ
      have hxi : x ≠ i := fun h ↦ hxΔ (h ▸ hiΔ)
      rw [deltaCycle_apply_of_notMem hxΔ, deltaCycle_apply_of_notMem hxΔ',
        Equiv.swap_apply_of_ne_of_ne hxi hx0]

/-- Remark `\label{r:exoticmonoid}`: the exotic left action by $\alpha_1^i$ on standardized
$i$-Shareshian pairs $(w, y) \mapsto (w, m(s_1) *_L y)$ (for $i > 0$) preserves standardized
$i$-Shareshian pairs. -/
theorem isStandardizedShareshianPair_exoticAlphaI {m : ℕ} {i : Fin (m + 2)} (hi : 0 < i.val)
    {w y : Equiv.Perm (Fin (m + 2))} (h : IsStandardizedShareshianPair i w y) :
    IsStandardizedShareshianPair i (standardizedExoticAlphaIAction (w, y)).1
      (standardizedExoticAlphaIAction (w, y)).2 := by
  dsimp only [standardizedExoticAlphaIAction]
  have h01 : (0 : Fin (m + 2)) < 1 := Fin.lt_def.2 (by simp [Nat.mod_eq_of_lt])
  rcases lt_or_gt_of_ne (y⁻¹.injective.ne h01.ne) with hlt | hgt
  · rw [weylLeftMonoid_of_lt hlt]
    obtain ⟨Δ, hΔ, hmax, hy, hanti⟩ := (isStandardizedShareshianPair_iff i w y).1 h
    have hiΔ : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ
    have hi0 : i ≠ 0 := Fin.ne_of_gt (Fin.lt_def.2 hi)
    have h0_not : (0 : Fin (m + 2)) ∉ Δ := by
      intro h0Δ
      have hmin0 : Δ.min' hΔ = 0 :=
        le_antisymm (Finset.min'_le Δ 0 h0Δ) (Fin.zero_le _)
      have hyinv : y⁻¹ = w⁻¹ * (deltaCycle i Δ hΔ hmax)⁻¹ * iCycle i := by
        rw [hy]; group
      have hy0 : y⁻¹ 0 = w⁻¹ 0 := by
        have hmin_eq : deltaCycle i Δ hΔ hmax 0 = i := by
          rw [← hmin0]; exact deltaCycle_apply_min (hmax := hmax)
        have hinv0 : (deltaCycle i Δ hΔ hmax)⁻¹ i = 0 :=
          (Equiv.symm_apply_eq (deltaCycle i Δ hΔ hmax)).2 hmin_eq.symm
        rw [hyinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, iCycle_apply_zero, hinv0]
      have hy1 : y⁻¹ 1 = w⁻¹ ((deltaCycle i Δ hΔ hmax)⁻¹ 0) := by
        have hic1 : iCycle i (1 : Fin (m + 2)) = 0 := by
          rw [iCycle_apply_of_pos_le (by simp [Nat.mod_eq_of_lt])
            (Fin.le_def.2 (by simp [Nat.mod_eq_of_lt]; omega))]
          ext; simp [Nat.mod_eq_of_lt]
        rw [hyinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hic1]
      have hgt0 : 0 < (deltaCycle i Δ hΔ hmax)⁻¹ 0 :=
        deltaCycle_symm_apply_gt_of_ne_max (hΔ := hΔ) (hmax := hmax) h0Δ hi0.symm
      have hmem0 : (deltaCycle i Δ hΔ hmax)⁻¹ 0 ∈ Δ :=
        (deltaCycle_apply_mem_iff (hmax := hmax) _).1 (by simp [h0Δ])
      rw [hy0, hy1] at hlt
      exact lt_asymm hlt (hanti h0Δ hmem0 hgt0)
    have hyinv : y⁻¹ = w⁻¹ * (deltaCycle i Δ hΔ hmax)⁻¹ * iCycle i := by
      rw [hy]; group
    have hy0 : y⁻¹ 0 = w⁻¹ (Δ.min' hΔ) := by
      have hinv_min : (deltaCycle i Δ hΔ hmax)⁻¹ i = Δ.min' hΔ :=
        (Equiv.symm_apply_eq (deltaCycle i Δ hΔ hmax)).2 (deltaCycle_apply_min (hmax := hmax)).symm
      rw [hyinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, iCycle_apply_zero, hinv_min]
    have hy1 : y⁻¹ 1 = w⁻¹ 0 := by
      have hic1 : iCycle i (1 : Fin (m + 2)) = 0 := by
        rw [iCycle_apply_of_pos_le (by simp [Nat.mod_eq_of_lt])
          (Fin.le_def.2 (by simp [Nat.mod_eq_of_lt]; omega))]
        ext; simp [Nat.mod_eq_of_lt]
      rw [hyinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hic1]
      have hfix0 : (deltaCycle i Δ hΔ hmax)⁻¹ 0 = 0 :=
        (Equiv.symm_apply_eq (deltaCycle i Δ hΔ hmax)).2 (deltaCycle_apply_of_notMem h0_not).symm
      change w⁻¹ ((deltaCycle i Δ hΔ hmax)⁻¹ 0) = w⁻¹ 0
      rw [hfix0]
    rw [hy0, hy1] at hlt
    set Δ' : Finset (Fin (m + 2)) := insert 0 Δ
    have hΔ' : Δ'.Nonempty := Finset.insert_nonempty 0 Δ
    have hmax' : Δ'.max' hΔ' = i :=
      (Finset.max'_eq_iff Δ' hΔ' i).2 ⟨Finset.mem_insert_of_mem hiΔ, fun x hx ↦
        (Finset.mem_insert.1 hx).elim (fun h ↦ h ▸ Fin.zero_le i)
          (fun h ↦ hmax ▸ Finset.le_max' Δ x h)⟩
    have hanti' : StrictAntiOn (⇑w⁻¹) (Δ' : Set (Fin (m + 2))) := by
      intro a ha b hb hab
      have hbΔ : b ∈ Δ :=
        (Finset.mem_insert.1 hb).resolve_left (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
      rcases Finset.mem_insert.1 ha with rfl | haΔ
      · rcases eq_or_lt_of_le (Finset.min'_le Δ b hbΔ) with hminb | hltb
        · exact hminb ▸ hlt
        · exact lt_trans (hanti (Finset.min'_mem Δ hΔ) hbΔ hltb) hlt
      · exact hanti haΔ hbΔ hab
    have hconj_swap : iCycle i * simpleSwap (0 : Fin (m + 1)) * (iCycle i)⁻¹ = Equiv.swap i 0 := by
      rw [simpleSwap_def, Equiv.mul_swap_eq_swap_mul, mul_assoc, mul_inv_cancel, mul_one]
      have hic0 : iCycle i ⟨(0 : Fin (m + 1)).val, by omega⟩ = i := by
        change iCycle i 0 = i; exact iCycle_apply_zero i
      have hic1 : iCycle i ⟨(0 : Fin (m + 1)).val + 1, by omega⟩ = 0 := by
        rw [iCycle_apply_of_pos_le (by simp) (Fin.le_def.2 (by simp; omega))]
        ext; simp
      rw [hic0, hic1]
    refine (isStandardizedShareshianPair_iff i w (simpleSwap (0 : Fin (m + 1)) * y)).2
      ⟨Δ', hΔ', hmax', ?_, hanti'⟩
    calc simpleSwap (0 : Fin (m + 1)) * y
        = (iCycle i)⁻¹ * (iCycle i * simpleSwap (0 : Fin (m + 1)) * (iCycle i)⁻¹ *
            deltaCycle i Δ hΔ hmax) * w := by rw [hy]; group
      _ = (iCycle i)⁻¹ * (Equiv.swap i 0 * deltaCycle i Δ hΔ hmax) * w := by rw [hconj_swap]
      _ = (iCycle i)⁻¹ * deltaCycle i Δ' hΔ' hmax' * w := by
          rw [swap_max_zero_mul_deltaCycle i hi Δ hΔ hmax h0_not hΔ' hmax']
  · rw [weylLeftMonoid_of_gt hgt]; exact h

end ExoticMonoid

end Papers.arxiv_2502_10912
