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

public import Papers.arxiv_2502_10912.MonoidProps

/-!
# Extended Monoid Action on $S_i$-Orbits and the $\mathfrak{S}_i$ Parabolic Subgroup

Section 5.2 (`\label{eq:secondfactormonoid}`--`\label{r:extended}`) of Colarusso--Evens
(`arXiv:2502.10912`) over a field $K$.

## Main declarations

* `Papers.arxiv_2502_10912.stabRightMonoidOp`: right monoid action $m(s_k) *_R Q$ on
  $S_i \backslash \mathrm{Fl}_n(K^n)$.
* `Papers.arxiv_2502_10912.IsLeftExtraRoot`, `isLeftExtraRoot_last_iff`: root index set
  $\mathfrak{S}_i = \{\alpha \in \Pi_{\mathfrak{g}} \mid P_\alpha \cdot [e_i] = B \cdot [e_i]\}$.
* `Papers.arxiv_2502_10912.leftParabolicLineStab`,
  `Papers.arxiv_2502_10912.minimalParabolic_orbit_stdLine_eq_borelLineOrb_iff`,
  `Papers.arxiv_2502_10912.minimalParabolic_eq_borel_mul_leftParabolicLineStab`,
  `Papers.arxiv_2502_10912.minimalParabolic_smul_pair_eq_borel_smul_leftStab`: parabolic line
  stabilizer $\mathrm{Stab}_{P_k}([e_i])$ and its orbit factorization.
* `Papers.arxiv_2502_10912.existsUnique_open_stabOrbit_in_leftParabolicLineStab_orbit`,
  `Papers.arxiv_2502_10912.stabLeftMonoidOp`, `Papers.arxiv_2502_10912.ExtendedRoot`,
  `Papers.arxiv_2502_10912.stabExtendedMonoidOp`: left monoid action $m(s_k) *_L Q$ and extended
  monoid action of $\mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$.
* `Papers.arxiv_2502_10912.topLeftMinimalParabolic`,
  `Papers.arxiv_2502_10912.leftParabolicLineStab_last_eq_topLeftMinimalParabolic_sup_center`,
  `Papers.arxiv_2502_10912.topLeftMinimalParabolicEquiv`,
  `Papers.arxiv_2502_10912.topLeftMinimalParabolicOrbitEquivLeftStabOrbit`,
  `Papers.arxiv_2502_10912.stabLeftMonoidOp_last_spec`: identification of
  $\mathrm{Stab}_{P_k}([e_{\mathrm{last}}])$ with $P_k^{n-1} \cdot Z(\mathrm{GL}_n(K))$ and the
  $\mathrm{GL}_{n-1}(K)$ left monoid action.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`):

* `\label{eq:secondfactormonoid}`: `stabRightMonoidOp`.
* `\label{eq:extraroots}`: `IsLeftExtraRoot`, `minimalParabolic_orbit_stdLine_eq_borelLineOrb_iff`.
* `\label{eq:secondhelper}`: `leftParabolicLineStab`,
  `minimalParabolic_eq_borel_mul_leftParabolicLineStab`,
  `minimalParabolic_smul_pair_eq_borel_smul_leftStab`.
* `\label{eq:leftmonoidSi}`, `\label{d:leftandright}`: `stabLeftMonoidOp`, `ExtendedRoot`,
  `stabExtendedMonoidOp`.
* `\label{r:extended}`: `isLeftExtraRoot_last_iff`, `topLeftMinimalParabolic`,
  `leftParabolicLineStab_last_eq_topLeftMinimalParabolic_sup_center`,
  `topLeftMinimalParabolicEquiv`, `topLeftMinimalParabolicOrbitEquivLeftStabOrbit`,
  `stabLeftMonoidOp_last_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Matrix.GeneralLinearGroup Module Module.CompleteFlag

/-! ### Section 5.2: Right monoid action, $\mathfrak{S}_i$, and left monoid action -/

section ExtendedMonoidDefs

variable (K : Type*) [Field K] {n : ℕ}

/-- Equation `\label{eq:secondfactormonoid}`: right monoid action $m(s_k) *_R Q$ on
$S_i \backslash \mathrm{Fl}_n(K^n)$. -/
noncomputable def stabRightMonoidOp [Infinite K] (i : Fin n) (k : Fin (n - 1)) :
    MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) →
      MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) :=
  rightMonoidOp (isIrreducible_borelLineStab K i) (finite_stab_completeFlag_quotient i)
    (isLocallyClosed_stab_orbit i) k

/-- Definitional unfolding of `stabRightMonoidOp`. -/
theorem stabRightMonoidOp_def [Infinite K] (i : Fin n) (k : Fin (n - 1)) :
    stabRightMonoidOp K i k = rightMonoidOp (isIrreducible_borelLineStab K i)
      (finite_stab_completeFlag_quotient i) (isLocallyClosed_stab_orbit i) k := by rfl

/-- Equation `\label{eq:extraroots}`: root index $k \in \mathfrak{S}_i$ iff
$k + 1 < i \vee i < k$ (equivalently $k \notin \{i - 1, i\}$). -/
@[expose] def IsLeftExtraRoot {n : ℕ} (i : Fin n) (k : Fin (n - 1)) : Prop :=
  k.val + 1 < i.val ∨ i.val < k.val

/-- Decidability of `IsLeftExtraRoot i k`. -/
instance instDecidableIsLeftExtraRoot {n : ℕ} (i : Fin n) (k : Fin (n - 1)) :
    Decidable (IsLeftExtraRoot i k) :=
  inferInstanceAs (Decidable (k.val + 1 < i.val ∨ i.val < k.val))

/-- Definitional unfolding of `IsLeftExtraRoot`. -/
theorem isLeftExtraRoot_def {n : ℕ} (i : Fin n) (k : Fin (n - 1)) :
    IsLeftExtraRoot i k ↔ k.val + 1 < i.val ∨ i.val < k.val := Iff.rfl

/-- Remark `\label{r:extended}`: for $i = \mathrm{last}$, $\mathfrak{S}_n = \{0, \dots, n - 3\}$
coincides with the simple roots of $\mathfrak{gl}(n - 1)$. -/
theorem isLeftExtraRoot_last_iff {m : ℕ} (k : Fin m) :
    IsLeftExtraRoot (Fin.last m) k ↔ k.val + 1 < m := by
  simp only [IsLeftExtraRoot, Fin.val_last]; omega

/-- The parabolic line stabilizer $\mathrm{Stab}_{P_k}([e_i]) = P_k \cap \mathrm{Stab}_G([e_i])$. -/
def leftParabolicLineStab (i : Fin n) (k : Fin (n - 1)) : Subgroup (GL (Fin n) K) :=
  minimalParabolic n K k ⊓ MulAction.stabilizer (GL (Fin n) K) (stdLine K i)

/-- Definitional unfolding of `leftParabolicLineStab`. -/
theorem leftParabolicLineStab_def (i : Fin n) (k : Fin (n - 1)) :
    leftParabolicLineStab K i k =
      minimalParabolic n K k ⊓ MulAction.stabilizer (GL (Fin n) K) (stdLine K i) := by rfl

/-- $S_i$ is always contained in $\mathrm{Stab}_{P_k}([e_i])$. -/
theorem borelLineStab_le_leftParabolicLineStab (i : Fin n) (k : Fin (n - 1)) :
    borelLineStab K i ≤ leftParabolicLineStab K i k := by
  rw [borelLineStab_def, leftParabolicLineStab_def]
  exact inf_le_inf_right _ (upperTriangularGroup_le_minimalParabolic n K k)

variable {K}

/-- Action of $g \in \mathrm{GL}_n(K)$ on `stdLine K i`. -/
private lemma gl_smul_stdLine (g : GL (Fin n) K) (i : Fin n) :
    g • stdLine K i =
      Projectivization.mk K ((g : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single i (1 : K) : Fin n → K))
        ((smul_ne_zero_iff_ne g).2
          (by intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i))) := by
  rw [stdLine_def]; rfl

/-- Matrix-entry characterization of `MulAction.stabilizer (GL (Fin n) K) (stdLine K i)`:
$g \cdot [e_i] = [e_i]$ iff all off-diagonal entries in column $i$ vanish. -/
theorem mem_stabilizer_stdLine_iff (i : Fin n) {g : GL (Fin n) K} :
    g ∈ MulAction.stabilizer (GL (Fin n) K) (stdLine K i) ↔
      ∀ r : Fin n, r ≠ i → (g : Matrix (Fin n) (Fin n) K) r i = 0 := by
  rw [MulAction.mem_stabilizer_iff, gl_smul_stdLine, stdLine_def, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩ r hri
    simpa [Units.smul_def, Matrix.mulVec_single_one, Pi.single_eq_of_ne hri] using
      (congrFun hc r).symm
  · intro hcol
    have hgii : (g : Matrix (Fin n) (Fin n) K) i i ≠ 0 := fun hz ↦ by
      have hvec : (g : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single i (1 : K) : Fin n → K) = 0 := by
        ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply]
        by_cases hri : r = i
        · subst hri; exact hz
        · exact hcol r hri
      have h0 := congrArg (fun v : Fin n → K ↦
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) hvec
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
      exact (one_ne_zero (α := K)) (by simpa using congrFun h0 i)
    refine ⟨Units.mk0 ((g : Matrix (Fin n) (Fin n) K) i i) hgii, ?_⟩
    ext r; change (g : Matrix (Fin n) (Fin n) K) i i * (Pi.single i (1 : K) : Fin n → K) r =
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single i (1 : K) : Fin n → K)) r
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hri : r = i
    · subst hri; simp
    · simp [Pi.single_eq_of_ne hri, hcol r hri]

/-- Matrix-entry characterization of `leftParabolicLineStab K i k`. -/
theorem mem_leftParabolicLineStab_iff (i : Fin n) (k : Fin (n - 1)) {g : GL (Fin n) K} :
    g ∈ leftParabolicLineStab K i k ↔
      g ∈ minimalParabolic n K k ∧
        ∀ r : Fin n, r ≠ i → (g : Matrix (Fin n) (Fin n) K) r i = 0 := by
  rw [leftParabolicLineStab_def, Subgroup.mem_inf, mem_stabilizer_stdLine_iff]

/-- Over an infinite field, `leftParabolicLineStab K i k` is Zariski-irreducible. -/
theorem isIrreducible_leftParabolicLineStab [Infinite K] (i : Fin n) (k : Fin (n - 1)) :
    @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K)
      (leftParabolicLineStab K i k : Set (GL (Fin n) K)) := by
  let V : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {M | (∀ r c : Fin n, c < r → ¬(r.val = k.val + 1 ∧ c.val = k.val) → M r c = 0) ∧
        ∀ r : Fin n, r ≠ i → M r i = 0}
      zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      add_mem' := fun hx hy ↦ ⟨fun r c h1 h2 ↦ by simp [hx.1 r c h1 h2, hy.1 r c h1 h2],
        fun r hr ↦ by simp [hx.2 r hr, hy.2 r hr]⟩
      smul_mem' := fun c _ hx ↦ ⟨fun r c' h1 h2 ↦ by simp [hx.1 r c' h1 h2],
        fun r hr ↦ by simp [hx.2 r hr]⟩ }
  have hEq : (leftParabolicLineStab K i k : Set (GL (Fin n) K)) =
      {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K) ∈ V} := by
    ext g; simp only [SetLike.mem_coe, mem_leftParabolicLineStab_iff, mem_minimalParabolic_iff,
      Set.mem_ofPred_eq, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, V]
  rw [hEq]
  exact isIrreducible_glSubspace V (g₀ := 1)
    ⟨fun r c hcr _ ↦ Matrix.one_apply_ne (ne_of_gt hcr), fun r hr ↦ Matrix.one_apply_ne hr⟩

/-- Equation `\label{eq:extraroots}`: $P_k \cdot [e_i] = B \cdot [e_i]$ iff
$k \in \mathfrak{S}_i$. -/
theorem minimalParabolic_orbit_stdLine_eq_borelLineOrb_iff (i : Fin n) (k : Fin (n - 1)) :
    MulAction.orbit (minimalParabolic n K k) (stdLine K i) = borelLineOrb K i ↔
      IsLeftExtraRoot i k := by
  have hsub : borelLineOrb K i ⊆ MulAction.orbit (minimalParabolic n K k) (stdLine K i) := by
    rw [borelLineOrb_def]
    rintro _ ⟨b, rfl⟩
    exact ⟨⟨b.1, upperTriangularGroup_le_minimalParabolic n K k b.2⟩, rfl⟩
  constructor
  · intro heq
    by_contra hnot
    simp only [IsLeftExtraRoot, not_or, not_lt] at hnot
    have hmem : swapGL K k • stdLine K i ∈ borelLineOrb K i :=
      heq ▸ ⟨⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩, rfl⟩
    let sw := Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩
    have hsvec : (swapGL K k : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single i (1 : K) : Fin n → K) =
        Pi.single (sw i) (1 : K) := by
      rw [swapGL_def, permutationGL_mulVec]; ext r
      simp only [Function.comp_apply, Pi.single_apply]
      have hiff : sw r = i ↔ r = sw i := by
        constructor <;> intro h
        · rw [← h, Equiv.swap_apply_self]
        · rw [h, Equiv.swap_apply_self]
      simp [sw, hiff]
    have hsm : swapGL K k • stdLine K i = stdLine K (sw i) := by
      rw [gl_smul_stdLine, stdLine_def, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simp [hsvec]⟩
    rw [hsm] at hmem
    have hsame : sw i = i := by
      by_contra hne
      exact Set.disjoint_left.1 (pairwise_disjoint_borelLineOrb K hne)
        (stdLine_mem_borelLineOrb K _) hmem
    have hcases : i.val = k.val ∨ i.val = k.val + 1 := by omega
    rcases hcases with hik | hik
    · have hval := congrArg Fin.val hsame
      have hsw : sw i = ⟨k.val + 1, by omega⟩ := by
        have hi : i = ⟨k.val, by omega⟩ := Fin.ext hik; simp [sw, hi]
      rw [hsw] at hval; dsimp at hval; omega
    · have hval := congrArg Fin.val hsame
      have hsw : sw i = ⟨k.val, by omega⟩ := by
        have hi : i = ⟨k.val + 1, by omega⟩ := Fin.ext hik; simp [sw, hi]
      rw [hsw] at hval; dsimp at hval; omega
  · intro hk
    refine subset_antisymm ?_ hsub
    rintro _ ⟨p, rfl⟩
    change p.1 • stdLine K i ∈ borelLineOrb K i
    rw [gl_smul_stdLine, mem_borelLineOrb_iff]
    have hgt (j : Fin n) (hij : i < j) : (p.1 : Matrix (Fin n) (Fin n) K) j i = 0 :=
      mem_minimalParabolic_iff.1 p.2 j i hij fun ⟨hj, hi⟩ ↦ by
        rcases hk with h1 | h2 <;> omega
    refine ⟨fun h0 ↦ ?_, fun j hij ↦ by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]; exact hgt j hij⟩
    have hpi : (p.1 : Matrix (Fin n) (Fin n) K) i i = 0 := by
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using h0
    have hrow : ∀ c : Fin n, i < c →
        ((p.1⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) c i = 0 := fun c hic ↦
      mem_minimalParabolic_iff.1 (inv_mem p.2) c i hic fun ⟨hc, hi⟩ ↦ by
        rcases hk with h1 | h2 <;> omega
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i i) p.1.val_inv
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
    have hsum0 : ∑ m : Fin n, (p.1 : Matrix (Fin n) (Fin n) K) i m *
        ((p.1⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) m i = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rcases lt_trichotomy m i with hlt | rfl | hgt'
        · rw [mem_minimalParabolic_iff.1 p.2 i m hlt fun ⟨hi, hm⟩ ↦ by
            rcases hk with h1 | h2 <;> omega, zero_mul]
        · rw [hpi, zero_mul]
        · rw [hrow m hgt', mul_zero]
    exact one_ne_zero (h1.symm.trans hsum0)

/-- For $k \in \mathfrak{S}_i$, $s_k$ lies in $\mathrm{Stab}_{P_k}([e_i])$. -/
theorem swapGL_mem_leftParabolicLineStab {i : Fin n} {k : Fin (n - 1)} (hk : IsLeftExtraRoot i k) :
    swapGL K k ∈ leftParabolicLineStab K i k := by
  refine (mem_leftParabolicLineStab_iff i k).2 ⟨swapGL_mem_minimalParabolic K k, fun r hri ↦ ?_⟩
  have h1 := TauCeti.coe_mul_permutationGL_apply (k := K) (1 : GL (Fin n) K)
    (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩) r i
  rw [one_mul, Units.val_one] at h1
  rw [swapGL_def, h1, Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by rcases hk with h1 | h2 <;> have := congrArg Fin.val h <;> dsimp at this <;> omega)
    (fun h ↦ by rcases hk with h1 | h2 <;> have := congrArg Fin.val h <;> dsimp at this <;> omega),
    Matrix.one_apply_ne hri]

/-- Equation `\label{eq:secondhelper}`: for $k \in \mathfrak{S}_i$,
$P_k = B \cdot \mathrm{Stab}_{P_k}([e_i])$ and
$P_k \cdot (F, [e_i]) = B \cdot (\mathrm{Stab}_{P_k}([e_i]) \cdot F, [e_i])$. -/
theorem minimalParabolic_eq_borel_mul_leftParabolicLineStab {i : Fin n} {k : Fin (n - 1)}
    (hk : IsLeftExtraRoot i k) {p : GL (Fin n) K} (hp : p ∈ minimalParabolic n K k) :
    ∃ b ∈ TauCeti.upperTriangularGroup (Fin n) K, ∃ s ∈ leftParabolicLineStab K i k,
      p = b * s := by
  have hp_orb : p • stdLine K i ∈ borelLineOrb K i :=
    (minimalParabolic_orbit_stdLine_eq_borelLineOrb_iff (K := K) i k).2 hk ▸ ⟨⟨p, hp⟩, rfl⟩
  rw [borelLineOrb_def] at hp_orb
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hp_orb
  refine ⟨b.1, b.2, b.1⁻¹ * p, (mem_leftParabolicLineStab_iff i k).2 ?_, by group⟩
  refine ⟨mul_mem (upperTriangularGroup_le_minimalParabolic n K k (inv_mem b.2)) hp, ?_⟩
  exact (mem_stabilizer_stdLine_iff i).1 (MulAction.mem_stabilizer_iff.2 (by
    rw [mul_smul, ← hb, Subgroup.smul_def, inv_smul_smul]))

/-- Equation `\label{eq:secondhelper}` on $\mathrm{Fl}_n(K^n) \times \mathbb{P}(K^n)$. -/
theorem minimalParabolic_smul_pair_eq_borel_smul_leftStab {i : Fin n} {k : Fin (n - 1)}
    (hk : IsLeftExtraRoot i k) (F : CompleteFlag K n (Fin n → K)) :
    (fun p : minimalParabolic n K k ↦ (p.1 • F, p.1 • stdLine K i)) '' Set.univ =
      {q | ∃ b ∈ TauCeti.upperTriangularGroup (Fin n) K, ∃ s ∈ leftParabolicLineStab K i k,
        q = (b • (s • F), b • stdLine K i)} := by
  ext ⟨F', L'⟩; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨p, rfl, rfl⟩
    obtain ⟨b, hb, s, hs, hp⟩ := minimalParabolic_eq_borel_mul_leftParabolicLineStab hk p.2
    have hsL : s • stdLine K i = stdLine K i :=
      MulAction.mem_stabilizer_iff.1 ((leftParabolicLineStab_def K i k ▸ hs).2)
    exact ⟨b, hb, s, hs, by rw [hp, mul_smul], by rw [hp, mul_smul, hsL]⟩
  · rintro ⟨b, hb, s, hs, rfl, rfl⟩
    have hsL : s • stdLine K i = stdLine K i :=
      MulAction.mem_stabilizer_iff.1 ((leftParabolicLineStab_def K i k ▸ hs).2)
    exact ⟨⟨b * s, mul_mem (upperTriangularGroup_le_minimalParabolic n K k hb)
      (leftParabolicLineStab_def K i k ▸ hs).1⟩, mul_smul b s F, by rw [mul_smul, hsL]⟩

private def block2Mat (k : Fin (n - 1)) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n) (Fin n) K :=
  fun r c ↦
    if r.val = k.val then if c.val = k.val then A 0 0 else if c.val = k.val + 1 then A 0 1 else 0
    else if r.val = k.val + 1 then
      if c.val = k.val then A 1 0 else if c.val = k.val + 1 then A 1 1 else 0
    else if r = c then 1 else 0

private lemma block2Mat_mul (k : Fin (n - 1)) (A B : Matrix (Fin 2) (Fin 2) K) :
    block2Mat k A * block2Mat k B = block2Mat k (A * B) := by
  let k₀ : Fin n := ⟨k.val, by omega⟩; let k₁ : Fin n := ⟨k.val + 1, by omega⟩
  have hk01 : k₀ ≠ k₁ := Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val))
  ext r c; rw [Matrix.mul_apply]
  have hsum_pair (f : Fin n → K) (hf : ∀ m, m ≠ k₀ → m ≠ k₁ → f m = 0) :
      ∑ m : Fin n, f m = f k₀ + f k₁ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k₀, k₁} : Finset (Fin n))) (fun m _ hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hf m hm.1 hm.2), Finset.sum_pair hk01]
  by_cases hr0 : r.val = k.val
  · rw [hsum_pair]
    · simp only [block2Mat, hr0, ↓reduceIte, k₀, k₁, Nat.add_eq_left,
        one_ne_zero, Matrix.mul_apply, Fin.sum_univ_two]
      by_cases hc0 : c.val = k.val
      · simp [hc0]
      · by_cases hc1 : c.val = k.val + 1 <;> simp [hc0, hc1]
    · intro m hm0 hm1
      have hm0' : m.val ≠ k.val := fun h ↦ hm0 (Fin.ext h)
      have hm1' : m.val ≠ k.val + 1 := fun h ↦ hm1 (Fin.ext h)
      simp [block2Mat, hr0, hm0', hm1']
  · by_cases hr1 : r.val = k.val + 1
    · rw [hsum_pair]
      · simp only [block2Mat, hr1, ↓reduceIte, k₀, k₁, Nat.add_eq_left,
          one_ne_zero, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hc0 : c.val = k.val
        · simp [hc0]
        · by_cases hc1 : c.val = k.val + 1 <;> simp [hc0, hc1]
      · intro m hm0 hm1
        have hm0' : m.val ≠ k.val := fun h ↦ hm0 (Fin.ext h)
        have hm1' : m.val ≠ k.val + 1 := fun h ↦ hm1 (Fin.ext h)
        simp [block2Mat, hr1, hm0', hm1']
    · rw [Finset.sum_eq_single r]
      · by_cases hrc : r = c
        · subst hrc; simp [block2Mat, hr0, hr1]
        · simp only [block2Mat, hr0, hr1, ↓reduceIte, one_mul, hrc]
      · intro m _ hmr; simp [block2Mat, hr0, hr1, Ne.symm hmr]
      · intro h; exact absurd (Finset.mem_univ r) h

private lemma block2Mat_one (k : Fin (n - 1)) :
    block2Mat (K := K) k (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext r c; rw [Matrix.one_apply]
  by_cases hr0 : r.val = k.val
  · by_cases hc0 : c.val = k.val
    · have hrc : r = c := Fin.ext (hr0.trans hc0.symm); simp [block2Mat, hc0, hrc]
    · have hrc : r ≠ c := fun h ↦ hc0 (h ▸ hr0)
      by_cases hc1 : c.val = k.val + 1 <;> simp [block2Mat, hr0, hc0, hc1, hrc]
  · by_cases hr1 : r.val = k.val + 1
    · by_cases hc1 : c.val = k.val + 1
      · have hrc : r = c := Fin.ext (hr1.trans hc1.symm); simp [block2Mat, hc1, hrc]
      · have hrc : r ≠ c := fun h ↦ hc1 (h ▸ hr1)
        by_cases hc0 : c.val = k.val <;> simp [block2Mat, hr1, hc0, hc1, hrc]
    · simp [block2Mat, hr0, hr1]

private def block2GL (k : Fin (n - 1)) (A : GL (Fin 2) K) : GL (Fin n) K where
  val := block2Mat k A.1
  inv := block2Mat k (A⁻¹ : GL (Fin 2) K).1
  val_inv := by rw [block2Mat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, block2Mat_one]
  inv_val := by rw [block2Mat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, block2Mat_one]

private lemma block2GL_mem_minimalParabolic (k : Fin (n - 1)) (A : GL (Fin 2) K) :
    block2GL k A ∈ minimalParabolic n K k := by
  rw [mem_minimalParabolic_iff]; intro r c hcr hnot
  change block2Mat k A.1 r c = 0; have hrc : r ≠ c := ne_of_gt hcr
  by_cases hr0 : r.val = k.val
  · have hc0 : c.val ≠ k.val := fun h ↦ hrc (Fin.ext (hr0.trans h.symm))
    have hc1 : c.val ≠ k.val + 1 := by have : c.val < r.val := hcr; omega
    simp [block2Mat, hr0, hc0, hc1]
  · by_cases hr1 : r.val = k.val + 1
    · have hc0 : c.val ≠ k.val := fun h ↦ hnot ⟨hr1, h⟩
      have hc1 : c.val ≠ k.val + 1 := fun h ↦ hrc (Fin.ext (hr1.trans h.symm))
      simp [block2Mat, hr1, hc0, hc1]
    · simp [block2Mat, hr0, hr1, hrc]

private lemma minimalParabolicToGL2_block2GL (k : Fin (n - 1)) (A : GL (Fin 2) K) :
    minimalParabolicToGL2 n K k ⟨block2GL k A, block2GL_mem_minimalParabolic k A⟩ = A := by
  refine Units.ext (Matrix.ext fun a b ↦ ?_)
  rw [minimalParabolicToGL2_apply]; change block2Mat k A.1 _ _ = _
  fin_cases a <;> fin_cases b <;> simp [block2Mat]

/-- For $k \in \mathfrak{S}_i$, the Levi projection `minimalParabolicToGL2 n K k` restricted to
$\mathrm{Stab}_{P_k}([e_i])$ is surjective onto $\mathrm{GL}_2(K)$. -/
theorem minimalParabolicToGL2_leftParabolicLineStab_surjective {i : Fin n} {k : Fin (n - 1)}
    (hk : IsLeftExtraRoot i k) (A : GL (Fin 2) K) :
    ∃ s : minimalParabolic n K k, s.1 ∈ leftParabolicLineStab K i k ∧
      minimalParabolicToGL2 n K k s = A := by
  have hi0 : i.val ≠ k.val := by rcases hk with h1 | h2 <;> omega
  have hi1 : i.val ≠ k.val + 1 := by rcases hk with h1 | h2 <;> omega
  refine ⟨⟨block2GL k A, block2GL_mem_minimalParabolic k A⟩,
    (mem_leftParabolicLineStab_iff i k).2 ⟨block2GL_mem_minimalParabolic k A, fun r hri ↦ ?_⟩,
    minimalParabolicToGL2_block2GL k A⟩
  change block2Mat k A.1 r i = 0
  by_cases hr0 : r.val = k.val
  · simp [block2Mat, hr0, hi0, hi1]
  · by_cases hr1 : r.val = k.val + 1 <;> simp [block2Mat, hr0, hr1, hi0, hi1, hri]

/-- Left parabolic saturation $\mathrm{Stab}_{P_k}([e_i]) \cdot F$ is Zariski-irreducible over an
infinite field. -/
theorem isIrreducible_leftParabolicLineStab_orbit [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    @IsIrreducible (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      (MulAction.orbit (leftParabolicLineStab K i k) F) := by
  have heq : MulAction.orbit (leftParabolicLineStab K i k) F =
      (fun g : GL (Fin n) K ↦ g • F) '' (leftParabolicLineStab K i k : Set (GL (Fin n) K)) := by
    ext G; simp [MulAction.mem_orbit_iff]
  rw [heq]
  exact isIrreducible_orbit_completeFlag (isIrreducible_leftParabolicLineStab i k) F

/-- Existence and uniqueness of the open dense $S_i$-orbit inside
$\mathrm{Stab}_{P_k}([e_i]) \cdot F$. -/
theorem existsUnique_open_stabOrbit_in_leftParabolicLineStab_orbit [Infinite K] (i : Fin n)
    (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K)) :
    let _ := completeFlagZariskiTopology n K
    let Y := MulAction.orbit (leftParabolicLineStab K i k) F
    ∃! Q : Set (CompleteFlag K n (Fin n → K)),
      (∃ F' ∈ Y, MulAction.orbit (borelLineStab K i) F' = Q) ∧
      (∃ U : Set (CompleteFlag K n (Fin n → K)), IsOpen U ∧ Y ∩ U = Q) ∧
      Y ⊆ closure Q ∧
      ∀ V : Set (CompleteFlag K n (Fin n → K)), IsOpen V → (Y ∩ V).Nonempty →
        (Q ∩ V).Nonempty := by
  let _ := completeFlagZariskiTopology n K
  have : Finite (MulAction.orbitRel.Quotient (borelLineStab K i)
      (CompleteFlag K n (Fin n → K))) := finite_stab_completeFlag_quotient i
  let f : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) →
      Set (CompleteFlag K n (Fin n → K)) := fun q ↦ MulAction.orbit (borelLineStab K i) q.out
  exact AlgebraicGeometry.existsUnique_isOpen_orbit_of_isIrreducible_finite_isLocallyClosed
    (isIrreducible_leftParabolicLineStab_orbit i k F)
    (fun s _ ⟨p, hp⟩ ↦ ⟨⟨s.1 * p.1,
      mul_mem (borelLineStab_le_leftParabolicLineStab K i k s.2) p.2⟩,
      by rw [← hp]; change (s.1 * p.1) • F = s.1 • (p.1 • F); exact mul_smul s.1 p.1 F⟩)
    ((Set.finite_range f).subset fun _ ⟨y, _, hy⟩ ↦ ⟨Quotient.mk'' y,
      hy ▸ MulAction.orbit_eq_iff.2 (Quotient.exact' (Quotient.out_eq'
        (Quotient.mk'' y : MulAction.orbitRel.Quotient (borelLineStab K i) _)))⟩)
    fun y _ ↦ isLocallyClosed_stab_orbit i y

variable (K)

/-- Equation `\label{eq:leftmonoidSi}`: left monoid action $m(s_k) *_L Q$ for
$k \in \mathfrak{S}_i$, defined as the unique open $S_i$-orbit in
$\mathrm{Stab}_{P_k}([e_i]) \cdot F$. -/
noncomputable def stabLeftMonoidOp [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (_hk : IsLeftExtraRoot i k) :
    MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) →
      MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) := fun q ↦
  Quotient.mk'' (Classical.choose (existsUnique_open_stabOrbit_in_leftParabolicLineStab_orbit
    (K := K) i k (Quotient.out q)).exists.choose_spec.1)

variable {K}

/-- Characteristic specification of `stabLeftMonoidOp` on any representative $F$. -/
theorem stabLeftMonoidOp_mk_spec [Infinite K] (i : Fin n) (k : Fin (n - 1))
    (hk : IsLeftExtraRoot i k) (F : CompleteFlag K n (Fin n → K)) :
    let _ := completeFlagZariskiTopology n K
    let Y := MulAction.orbit (leftParabolicLineStab K i k) F
    ∃ F' ∈ Y, stabLeftMonoidOp K i k hk (Quotient.mk'' F) = Quotient.mk'' F' ∧
      (∃ U : Set (CompleteFlag K n (Fin n → K)),
        IsOpen U ∧ Y ∩ U = MulAction.orbit (borelLineStab K i) F') ∧
      Y ⊆ closure (MulAction.orbit (borelLineStab K i) F') := by
  let _ := completeFlagZariskiTopology n K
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
  exact ⟨_, hY ▸ hF'.1, rfl, ⟨U, hU, by rw [← hY, hUQ, hF'.2]⟩,
    by rw [← hY, hF'.2]; exact hex.exists.choose_spec.2.2.1⟩

variable (K)

/-- Remark `\label{r:extended}`: the top-left embedded rank-one minimal parabolic subgroup
$P_k^m \hookrightarrow \mathrm{GL}_{m + 1}(K)$ consisting of matrices in
`minimalParabolic (m + 1) K k` fixing the last standard basis vector $e_{\mathrm{last}}$
literally. -/
def topLeftMinimalParabolic (m : ℕ) (k : Fin m) : Subgroup (GL (Fin (m + 1)) K) where
  carrier := {g | g ∈ minimalParabolic (m + 1) K k ∧
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) = 1 ∧
    ∀ r : Fin (m + 1), r < Fin.last m →
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) r (Fin.last m) = 0}
  one_mem' := ⟨one_mem _, by simp, fun r hr ↦ Matrix.one_apply_ne hr.ne⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_, fun r hr ↦ ?_⟩
    · simp only [Units.val_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Fin.last m)]
      · rw [ha.2.1, hb.2.1, mul_one]
      · intro j _ hj
        rw [hb.2.2 j (lt_of_le_of_ne (Fin.le_last j) hj), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_ne j (Fin.last m) with rfl | hj
      · rw [ha.2.2 r hr, zero_mul]
      · rw [hb.2.2 j (lt_of_le_of_ne (Fin.le_last j) hj), mul_zero]
  inv_mem' {a} ha := by
    have hinvP : a⁻¹ ∈ minimalParabolic (m + 1) K k := inv_mem ha.1
    have hprod : ((a⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
        (a : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = 1 := a.inv_val
    have hcol (r : Fin (m + 1)) :
        ((a⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) r (Fin.last m) =
          if r = Fin.last m then 1 else 0 := by
      have h1 := congrFun (congrFun hprod r) (Fin.last m)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [Finset.sum_eq_single (Fin.last m)] at h1
      · simpa [ha.2.1] using h1
      · intro j _ hj
        rw [ha.2.2 j (lt_of_le_of_ne (Fin.le_last j) hj), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact ⟨hinvP, by simpa using hcol (Fin.last m), fun r hr ↦ by simpa [hr.ne] using hcol r⟩

/-- Matrix-entry characterization of `topLeftMinimalParabolic K m k`. -/
@[simp, grind =]
theorem mem_topLeftMinimalParabolic_iff (m : ℕ) (k : Fin m) {g : GL (Fin (m + 1)) K} :
    g ∈ topLeftMinimalParabolic K m k ↔
      g ∈ minimalParabolic (m + 1) K k ∧
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) = 1 ∧
        ∀ r : Fin (m + 1), r < Fin.last m →
          (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) r (Fin.last m) = 0 := Iff.rfl

/-- `topLeftBorel K m` is contained in `topLeftMinimalParabolic K m k`. -/
theorem topLeftBorel_le_topLeftMinimalParabolic (m : ℕ) (k : Fin m) :
    topLeftBorel K m ≤ topLeftMinimalParabolic K m k :=
  fun _ hg ↦ let ⟨h1, h2, h3⟩ := (mem_topLeftBorel_iff K m).1 hg
    ⟨upperTriangularGroup_le_minimalParabolic (m + 1) K k h1, h2, h3⟩

/-- Remark `\label{r:extended}` ($i = n$ in one-based notation):
$\mathrm{Stab}_{P_k}([e_{\mathrm{last}}]) = P_k^{n - 1} \cdot Z(\mathrm{GL}_n(K))$. -/
theorem leftParabolicLineStab_last_eq_topLeftMinimalParabolic_sup_center (m : ℕ) (k : Fin m) :
    leftParabolicLineStab K (Fin.last m) k =
      topLeftMinimalParabolic K m k ⊔ Subgroup.center (GL (Fin (m + 1)) K) := by
  apply le_antisymm
  · intro g hg
    rw [mem_leftParabolicLineStab_iff] at hg
    have hglast :
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) ≠ 0 := by
      intro hz
      have hvec : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ
          (Pi.single (Fin.last m) (1 : K) : Fin (m + 1) → K) = 0 := by
        ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply]
        by_cases hrl : r = Fin.last m
        · subst hrl; exact hz
        · exact hg.2 r hrl
      have h0 := congrArg (fun v : Fin (m + 1) → K ↦
        ((g⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *ᵥ v) hvec
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
      exact (one_ne_zero (α := K)) (by simpa using congrFun h0 (Fin.last m))
    let u : Kˣ :=
      Units.mk0 ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m)) hglast
    let z : GL (Fin (m + 1)) K := Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u
    have hzZ : z ∈ Subgroup.center (GL (Fin (m + 1)) K) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨u, rfl⟩
    have hzinv : z⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u⁻¹ := (map_inv _ u).symm
    have hzinvP : z⁻¹ ∈ minimalParabolic (m + 1) K k := by
      refine upperTriangularGroup_le_minimalParabolic (m + 1) K k ?_
      rw [hzinv]
      refine TauCeti.UpperTriangularGroup.mem_iff.2 fun r c hcr ↦ ?_
      change Matrix.scalar (Fin (m + 1)) (u⁻¹ : Kˣ).1 r c = 0
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (ne_of_gt (show c < r from hcr))]
    have hp : g * z⁻¹ ∈ topLeftMinimalParabolic K m k := by
      refine ⟨mul_mem hg.1 hzinvP, ?_, fun r hr ↦ ?_⟩
      · have hval :
            ((g * z⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
              (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
                Matrix.scalar (Fin (m + 1)) (u⁻¹ : Kˣ).1 := by
          rw [Units.val_mul, hzinv]; rfl
        rw [hval, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
        · rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
          exact mul_inv_cancel₀ hglast
        · intro j _ hj
          rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hval :
            ((g * z⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
              (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
                Matrix.scalar (Fin (m + 1)) (u⁻¹ : Kˣ).1 := by
          rw [Units.val_mul, hzinv]; rfl
        rw [hval, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
        · rw [hg.2 r hr.ne, zero_mul]
        · intro j _ hj
          rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [show g = (g * z⁻¹) * z by group]
    exact mul_mem (Subgroup.mem_sup_left hp) (Subgroup.mem_sup_right hzZ)
  · refine sup_le ?_ ?_
    · intro g hg
      exact (mem_leftParabolicLineStab_iff (K := K) (Fin.last m) k).2
        ⟨hg.1, fun r hr ↦ hg.2.2 r (lt_of_le_of_ne (Fin.le_last r) hr)⟩
    · intro z hz
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨u, rfl⟩ := hz
      refine (mem_leftParabolicLineStab_iff (K := K) (Fin.last m) k).2
        ⟨upperTriangularGroup_le_minimalParabolic (m + 1) K k
          (TauCeti.UpperTriangularGroup.mem_iff.2 fun r c hcr ↦ ?_), fun r hr ↦ ?_⟩
      · change Matrix.scalar (Fin (m + 1)) (u : K) r c = 0
        rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (ne_of_gt (show c < r from hcr))]
      · change Matrix.scalar (Fin (m + 1)) (u : K) r (Fin.last m) = 0
        rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hr]

variable {K}

private def embedTopLeftMat {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0)) (fun r ↦ Fin.lastCases 0 (fun c ↦ M r c))

private lemma embedTopLeftMat_one (m : ℕ) :
    embedTopLeftMat (K := K) (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext r c
  refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun c' ↦ ?_) c
  · simp [embedTopLeftMat]
  · simp [embedTopLeftMat, Matrix.one_apply, (Fin.castSucc_lt_last c').ne']
  · simp [embedTopLeftMat, Matrix.one_apply, (Fin.castSucc_lt_last r').ne]
  · simp [embedTopLeftMat, Matrix.one_apply]

private lemma embedTopLeftMat_mul {m : ℕ} (M N : Matrix (Fin m) (Fin m) K) :
    embedTopLeftMat (M * N) = embedTopLeftMat M * embedTopLeftMat N := by
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun c' ↦ ?_) c
  · simp [embedTopLeftMat]
  · simp [embedTopLeftMat]
  · simp [embedTopLeftMat]
  · simp [embedTopLeftMat, Matrix.mul_apply]

private def embedTopLeftGL {m : ℕ} (A : GL (Fin m) K) : GL (Fin (m + 1)) K where
  val := embedTopLeftMat A.1
  inv := embedTopLeftMat (A⁻¹ : GL (Fin m) K).1
  val_inv := by
    rw [← embedTopLeftMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      embedTopLeftMat_one]
  inv_val := by
    rw [← embedTopLeftMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      embedTopLeftMat_one]

variable (K)

/-- Remark `\label{r:extended}`: for $k \in \mathfrak{S}_{\mathrm{last}}$ ($k + 1 < m$), the
top-left embedded minimal parabolic $P_k^m \le \mathrm{GL}_{m + 1}(K)$ is canonically isomorphic
to the minimal parabolic subgroup $P_k \le \mathrm{GL}_m(K)$. -/
noncomputable def topLeftMinimalParabolicEquiv (m : ℕ) (k : Fin m) (hk : k.val + 1 < m) :
    topLeftMinimalParabolic K m k ≃* minimalParabolic m K ⟨k.val, by omega⟩ where
  toFun g :=
    ⟨{ val := (g.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix Fin.castSucc Fin.castSucc
       inv := ((g.1⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix
         Fin.castSucc Fin.castSucc
       val_inv := by
         ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
         have hprod := congrFun (congrFun g.1.val_inv (Fin.castSucc r)) (Fin.castSucc c)
         rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply,
           g.2.2.2 (Fin.castSucc r) (Fin.castSucc_lt_last r), zero_mul, add_zero] at hprod
         simp only [Fin.castSucc_inj] at hprod
         exact hprod
       inv_val := by
         ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
         have hprod := congrFun (congrFun g.1.inv_val (Fin.castSucc r)) (Fin.castSucc c)
         have hinv_last : (g.1).inv (Fin.castSucc r) (Fin.last m) = 0 :=
           g⁻¹.2.2.2 (Fin.castSucc r) (Fin.castSucc_lt_last r)
         rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply,
           hinv_last, zero_mul, add_zero] at hprod
         simp only [Fin.castSucc_inj] at hprod
         exact hprod },
     mem_minimalParabolic_iff.2 fun r c hcr hne ↦
       mem_minimalParabolic_iff.1 g.2.1 (Fin.castSucc r) (Fin.castSucc c) hcr hne⟩
  invFun A :=
    ⟨embedTopLeftGL A.1,
     ⟨mem_minimalParabolic_iff.2 fun r c hcr hne ↦ by
        induction r using Fin.lastCases with
        | last =>
          induction c using Fin.lastCases with
          | last => exact (lt_irrefl _ hcr).elim
          | cast c' => simp [embedTopLeftGL, embedTopLeftMat]
        | cast r' =>
          induction c using Fin.lastCases with
          | last => simp [embedTopLeftGL, embedTopLeftMat]
          | cast c' =>
            simp only [embedTopLeftGL, embedTopLeftMat, Fin.lastCases_castSucc]
            exact mem_minimalParabolic_iff.1 A.2 r' c' hcr hne,
      by simp [embedTopLeftGL, embedTopLeftMat],
      fun r hr ↦ by
        induction r using Fin.lastCases with
        | last => exact (lt_irrefl _ hr).elim
        | cast r' => simp [embedTopLeftGL, embedTopLeftMat]⟩⟩
  left_inv g := by
    apply Subtype.ext; apply Units.ext; ext r c
    induction r using Fin.lastCases with
    | last =>
      induction c using Fin.lastCases with
      | last => simpa [embedTopLeftGL, embedTopLeftMat] using g.2.2.1.symm
      | cast c' =>
        simp only [embedTopLeftGL, embedTopLeftMat, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (mem_minimalParabolic_iff.1 g.2.1 (Fin.last m) (Fin.castSucc c')
          (Fin.castSucc_lt_last c') (fun h ↦ by simp at h; omega)).symm
    | cast r' =>
      induction c using Fin.lastCases with
      | last =>
        simp only [embedTopLeftGL, embedTopLeftMat, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact (g.2.2.2 (Fin.castSucc r') (Fin.castSucc_lt_last r')).symm
      | cast c' => simp [embedTopLeftGL, embedTopLeftMat]
  right_inv A := by
    apply Subtype.ext; apply Units.ext; ext r c
    simp [embedTopLeftGL, embedTopLeftMat]
  map_mul' g h := by
    apply Subtype.ext; apply Units.ext; ext r c
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.submatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_castSucc]
    rw [g.2.2.2 (Fin.castSucc r) (Fin.castSucc_lt_last r), zero_mul, add_zero]

/-- Remark `\label{r:extended}`: $\mathrm{Stab}_{P_k}([e_{\mathrm{last}}])$-orbits on
$\mathrm{Fl}_{m + 1}(K^{m + 1})$ coincide with $P_k^m$-orbits. -/
theorem orbit_leftParabolicLineStab_last_eq_orbit_topLeftMinimalParabolic (m : ℕ) (k : Fin m)
    (F : CompleteFlag K (m + 1) (Fin (m + 1) → K)) :
    MulAction.orbit (leftParabolicLineStab K (Fin.last m) k) F =
      MulAction.orbit (topLeftMinimalParabolic K m k) F := by
  have hle : topLeftMinimalParabolic K m k ≤ leftParabolicLineStab K (Fin.last m) k := by
    rw [leftParabolicLineStab_last_eq_topLeftMinimalParabolic_sup_center]; exact le_sup_left
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    have hs : (s : GL (Fin (m + 1)) K) ∈
        topLeftMinimalParabolic K m k ⊔ Subgroup.center (GL (Fin (m + 1)) K) := by
      rw [← leftParabolicLineStab_last_eq_topLeftMinimalParabolic_sup_center]; exact s.2
    have hnorm : Subgroup.center (GL (Fin (m + 1)) K) ≤
        Subgroup.normalizer (topLeftMinimalParabolic K m k : Set (GL (Fin (m + 1)) K)) :=
      fun z hz ↦ by
        rw [Subgroup.mem_normalizer_iff]; intro x
        have hcomm : z * x * z⁻¹ = x := by rw [← Subgroup.mem_center_iff.1 hz x]; group
        rw [hcomm]
    rw [Subgroup.mem_sup_of_right_le_normalizer_left hnorm] at hs
    obtain ⟨p, hp, z, hz, hpz⟩ := hs
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨u, rfl⟩ := hz
    refine ⟨⟨p, hp⟩, ?_⟩
    change p • F = (s : GL (Fin (m + 1)) K) • F
    rw [← hpz, mul_smul, scalar_smul_completeFlag]
  · rintro _ ⟨p, rfl⟩; exact ⟨⟨p.1, hle p.2⟩, rfl⟩

/-- Remark `\label{r:extended}`: canonical orbit-space bijection
$P_k^m \backslash \mathrm{Fl}_{m + 1}(K^{m + 1}) \simeq
\mathrm{Stab}_{P_k}([e_{\mathrm{last}}]) \backslash \mathrm{Fl}_{m + 1}(K^{m + 1})$. -/
noncomputable def topLeftMinimalParabolicOrbitEquivLeftStabOrbit (m : ℕ) (k : Fin m) :
    MulAction.orbitRel.Quotient (topLeftMinimalParabolic K m k)
      (CompleteFlag K (m + 1) (Fin (m + 1) → K)) ≃
      MulAction.orbitRel.Quotient (leftParabolicLineStab K (Fin.last m) k)
        (CompleteFlag K (m + 1) (Fin (m + 1) → K)) :=
  have hle : topLeftMinimalParabolic K m k ≤ leftParabolicLineStab K (Fin.last m) k := by
    rw [leftParabolicLineStab_last_eq_topLeftMinimalParabolic_sup_center]; exact le_sup_left
  Equiv.ofBijective
    (Quotient.lift (fun F ↦ (Quotient.mk'' F :
        MulAction.orbitRel.Quotient (leftParabolicLineStab K (Fin.last m) k) _))
      fun _ F ⟨p, hp⟩ ↦ Quotient.sound' ⟨⟨p.1, hle p.2⟩, hp⟩)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun F₁ F₂ hF ↦ by
        obtain ⟨s, hs⟩ := Quotient.exact' hF
        have hmem : F₁ ∈ MulAction.orbit (leftParabolicLineStab K (Fin.last m) k) F₂ := ⟨s, hs⟩
        rw [orbit_leftParabolicLineStab_last_eq_orbit_topLeftMinimalParabolic] at hmem
        obtain ⟨p, hp⟩ := hmem
        exact Quotient.sound' ⟨p, hp⟩) h,
     fun q ↦ Quotient.inductionOn' q fun F ↦ ⟨Quotient.mk'' F, rfl⟩⟩

/-- Remark `\label{r:extended}`: at $i = \mathrm{last}$, `stabLeftMonoidOp` selects the unique
Zariski-open dense $B_m$-orbit inside $P_k^m \cdot F$. -/
theorem stabLeftMonoidOp_last_spec [Infinite K] (m : ℕ) (k : Fin m)
    (hk : IsLeftExtraRoot (Fin.last m) k) (F : CompleteFlag K (m + 1) (Fin (m + 1) → K)) :
    let _ := completeFlagZariskiTopology (m + 1) K
    let Y := MulAction.orbit (topLeftMinimalParabolic K m k) F
    ∃ F' ∈ Y, stabLeftMonoidOp K (Fin.last m) k hk (Quotient.mk'' F) = Quotient.mk'' F' ∧
      (∃ U : Set (CompleteFlag K (m + 1) (Fin (m + 1) → K)),
        IsOpen U ∧ Y ∩ U = MulAction.orbit (topLeftBorel K m) F') ∧
      Y ⊆ closure (MulAction.orbit (topLeftBorel K m) F') := by
  let _ := completeFlagZariskiTopology (m + 1) K
  have hY : MulAction.orbit (leftParabolicLineStab K (Fin.last m) k) F =
      MulAction.orbit (topLeftMinimalParabolic K m k) F :=
    orbit_leftParabolicLineStab_last_eq_orbit_topLeftMinimalParabolic K m k F
  have hB (G : CompleteFlag K (m + 1) (Fin (m + 1) → K)) :
      MulAction.orbit (borelLineStab K (Fin.last m)) G =
        MulAction.orbit (topLeftBorel K m) G := by
    apply le_antisymm
    · rintro _ ⟨s, rfl⟩
      have h1 := (topLeftBorelOrbitEquivLastStabOrbit K m).apply_eq_iff_eq
        (x := (Quotient.mk'' (s • G) : MulAction.orbitRel.Quotient (topLeftBorel K m) _))
        (y := (Quotient.mk'' G : MulAction.orbitRel.Quotient (topLeftBorel K m) _))
      simp only [topLeftBorelOrbitEquivLastStabOrbit_mk] at h1
      obtain ⟨b, hb⟩ := Quotient.exact' (h1.1 (Quotient.sound' ⟨s, rfl⟩))
      exact ⟨b, hb⟩
    · rintro _ ⟨b, rfl⟩
      have hle : topLeftBorel K m ≤ borelLineStab K (Fin.last m) := by
        rw [borelLineStab_last_eq_topLeftBorel_sup_center]; exact le_sup_left
      exact ⟨⟨b.1, hle b.2⟩, rfl⟩
  obtain ⟨F', hF'Y, hact, ⟨U, hU, hYU⟩, hdense⟩ :=
    stabLeftMonoidOp_mk_spec (K := K) (Fin.last m) k hk F
  exact ⟨F', hY ▸ hF'Y, hact, ⟨U, hU, by rw [← hY, hYU, hB]⟩, by rw [← hY, ← hB]; exact hdense⟩

end ExtendedMonoidDefs

/-- Definition `\label{d:leftandright}`: index set $\mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$
for the extended monoid action on $S_i \backslash \mathrm{Fl}_n(K^n)$. -/
abbrev ExtendedRoot (n : ℕ) (i : Fin n) : Type :=
  {k : Fin (n - 1) // IsLeftExtraRoot i k} ⊕ Fin (n - 1)

/-- Definition `\label{d:leftandright}`: the extended monoid action of
$\mathfrak{S}_i \amalg \Pi_{\mathfrak{g}}$ on $S_i \backslash \mathrm{Fl}_n(K^n)$. -/
noncomputable def stabExtendedMonoidOp (K : Type*) [Field K] [Infinite K] {n : ℕ} (i : Fin n) :
    ExtendedRoot n i →
      MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) →
      MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))
  | .inl k => stabLeftMonoidOp K i k.1 k.2
  | .inr k => stabRightMonoidOp K i k

/-- Left-factor evaluation of `stabExtendedMonoidOp`. -/
@[simp, grind =]
theorem stabExtendedMonoidOp_inl (K : Type*) [Field K] [Infinite K] {n : ℕ} (i : Fin n)
    (k : {k : Fin (n - 1) // IsLeftExtraRoot i k})
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    stabExtendedMonoidOp K i (.inl k) q = stabLeftMonoidOp K i k.1 k.2 q := by rfl

/-- Right-factor evaluation of `stabExtendedMonoidOp`. -/
@[simp, grind =]
theorem stabExtendedMonoidOp_inr (K : Type*) [Field K] [Infinite K] {n : ℕ} (i : Fin n)
    (k : Fin (n - 1))
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    stabExtendedMonoidOp K i (.inr k) q = stabRightMonoidOp K i k q := by rfl

end Papers.arxiv_2502_10912
