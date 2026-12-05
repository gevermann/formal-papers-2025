module

public import PaperLib.Analysis.LocallyConvex.UniformCone
public import Papers.arxiv_2504_07546.PexiderStability

/-!
# Jensen, Linear, Extended-Real, and uc-Cone Stability Corollaries

This module formalizes Theorems 2.4 and 2.5 and Corollaries 2.7, 2.8, 2.9, and 2.10 of
Jafar Mohammadpour, Abbas Najati, and Iz-iddine EL-Fassi, *Hyers-Ulam Type Stability of the
Pexiderized Cauchy Functional Equation in Locally Convex Cones* (`arXiv:2504.07546`, Section 2,
lines 167–189 and 332–387 of `main.tex`).

## Main declarations

- `Papers.arxiv_2504_07546.corollary_2_7`: Hyers–Ulam stability of the Jensen equation
  `2 • f ((1 / 2) • (x + y)) ∈ v(f(x) + f(y))v` deduced from Theorem 2.6 (modified
  `[NR2, Theorem 1]`).
- `Papers.arxiv_2504_07546.theorem_2_5`: Hyers–Ulam stability of additive Jensen operators
  (`[NR2, Theorem 1]`).
- `Papers.arxiv_2504_07546.corollary_2_8`: Hyers–Ulam stability of `ℝ≥0`-linear operators
  `f(α • x + y) ∈ v(α • f(x) + f(y))v` deduced from Theorem 2.6 (modified `[NR1, Theorem 1]`).
- `Papers.arxiv_2504_07546.theorem_2_4`: sharp Hyers–Ulam stability of `ℝ≥0`-linear operators
  (`[NR1, Theorem 1]`).
- `Papers.arxiv_2504_07546.corollary_2_9_extendedReal` and
  `Papers.arxiv_2504_07546.corollary_2_9_ennreal`: specializations of Theorem 2.6 to the
  extended real cone `ℝ ∪ {+∞}` (`ExtendedRealCone`) and extended nonnegative reals `ℝ≥0∞`.
- `Papers.arxiv_2504_07546.corollary_2_10`: specialization of Theorem 2.6 to separated,
  sequentially symmetrically complete full uc-cones.

## Source correspondence

- Theorem 2.4 (`[NR1, Theorem 1]`, `main.tex:169-175`): `Papers.arxiv_2504_07546.theorem_2_4`.
- Theorem 2.5 (`[NR2, Theorem 1]`, `main.tex:179-189`): `Papers.arxiv_2504_07546.theorem_2_5`.
- Corollary 2.7 (`main.tex:333-344`): `Papers.arxiv_2504_07546.corollary_2_7`.
- Corollary 2.8 (`main.tex:345-356`): `Papers.arxiv_2504_07546.corollary_2_8`.
- Corollary 2.9 (`main.tex:357-372`): `Papers.arxiv_2504_07546.corollary_2_9_extendedReal` and
  `Papers.arxiv_2504_07546.corollary_2_9_ennreal`.
- Corollary 2.10 (`main.tex:375-387`): `Papers.arxiv_2504_07546.corollary_2_10`.

## Formalization notes

- In Theorem 2.4 (`main.tex:169-175`) and Corollary 2.8 (`main.tex:345-356`), the source omits
  the boundedness assumption on `f(0)` (used implicitly when Corollary 2.8 invokes Theorem 2.6;
  without it, constant `+∞` on `ExtendedRealCone` satisfies `f(α • x + y) ∈ v(α • f(x) + f(y))v`
  while no `0`-preserving `ℝ≥0`-linear operator `L` satisfies `L(0) = 0 ∈ (γ • v)(+∞)(γ • v)`).
  See `README.md#formalization-notes`.
- In Theorems 2.4 and 2.5 (`main.tex:171, 180`), antisymmetry of the preorder on `C₂` follows
  automatically from `IsSeparatedFullCone C₂` via `lemma_2_1`, so omitting it strictly
  generalizes both statements.
-/

public section

open Filter Set Topology ConvexCone
open scoped NNReal ENNReal

namespace Papers.arxiv_2504_07546

private lemma isConeBounded_of_mem_symmConeNhds {P : Type*} [AddCommMonoid P] [Preorder P]
    [Module ℝ≥0 P] [IsPreorderedCone P] {V : Set P} {u b a : P}
    (hb : IsConeBounded V b) (hu : IsConeBounded V u) (ha : a ∈ symmConeNhds u b) :
    IsConeBounded V a := by
  rw [mem_symmConeNhds_iff] at ha
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨ρ, hρ, hb_lo⟩ := hb.1 w hw
    obtain ⟨l, hl, hu_up⟩ := hu.2 w hw
    refine ⟨l + ρ, add_pos hl hρ, ?_⟩
    calc (0 : P) ≤ b + ρ • w := hb_lo
      _ ≤ (a + u) + ρ • w := IsPreorderedCone.add_le_add_right b (a + u) (ρ • w) ha.2
      _ ≤ (a + l • w) + ρ • w :=
          IsPreorderedCone.add_le_add_right _ _ (ρ • w)
            (by simpa [add_comm] using IsPreorderedCone.add_le_add_right u (l • w) a hu_up)
      _ = a + (l + ρ) • w := by rw [add_smul, add_assoc]
  · obtain ⟨l₁, hl₁, hb_up⟩ := hb.2 w hw
    obtain ⟨l₂, hl₂, hu_up⟩ := hu.2 w hw
    refine ⟨l₁ + l₂, add_pos hl₁ hl₂, ?_⟩
    calc a ≤ b + u := ha.1
      _ ≤ l₁ • w + l₂ • w := IsPreorderedCone.add_le_add hb_up hu_up
      _ = (l₁ + l₂) • w := (add_smul l₁ l₂ w).symm

/-! ### 1. Jensen Stability (Corollary 2.7 and Theorem 2.5) -/

/-- **Corollary 2.7 (Modified version of `[NR2, Theorem 1]`):** If `f : C₁ → C₂` satisfies
`2 • f ((1 / 2) • (x + y)) ∈ v(f(x) + f(y))v` for a bounded `v ∈ C₂.zeroNhds` and `f(0)` is
bounded, then there exists a unique additive mapping `A : C₁ → C₂` and a positive scalar `ρ : ℝ≥0`
such that `A(x) ∈ (ρ • v)(f(x))(ρ • v)` for all `x : C₁`. -/
theorem corollary_2_7 (C₁ : LocallyConvexCone) (C₂ : FullLocallyConvexCone)
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    {v : C₂} (hv : v ∈ C₂.zeroNhds) (hv_bdd : IsConeBounded C₂.zeroNhds v)
    {f : C₁ → C₂}
    (hjensen : ∀ x y : C₁,
      (2 : ℝ≥0) • f ((1 / 2 : ℝ≥0) • (x + y)) ∈ symmConeNhds v (f x + f y))
    (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0)) :
    ∃! A : C₁ → C₂,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ x : C₁, A x ∈ symmConeNhds (ρ • v) (f x) := by
  let g : C₁ → C₂ := fun x ↦ (1 / 2 : ℝ≥0) • f ((2 : ℝ≥0) • x)
  have hv_half : (1 / 2 : ℝ≥0) • v ∈ C₂.zeroNhds :=
    C₂.isAbstractZeroNhds.smul_mem v hv (1 / 2 : ℝ≥0) (by norm_num)
  have hv_half_bdd : IsConeBounded C₂.zeroNhds ((1 / 2 : ℝ≥0) • v) :=
    hv_bdd.smul C₂.isAbstractZeroNhds (1 / 2 : ℝ≥0)
  have hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds ((1 / 2 : ℝ≥0) • v) (g x + g y) := by
    intro x y
    have hs := smul_mem_symmConeNhds (1 / 2 : ℝ≥0) (hjensen ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y))
    have hmid : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x + (2 : ℝ≥0) • y) = x + y := by
      rw [← smul_add (2 : ℝ≥0) x y, ← mul_smul]
      norm_num
    have hlhs : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • f ((1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x + (2 : ℝ≥0) • y))) =
        f (x + y) := by
      rw [hmid, ← mul_smul]
      norm_num
    have hrhs : (1 / 2 : ℝ≥0) • (f ((2 : ℝ≥0) • x) + f ((2 : ℝ≥0) • y)) = g x + g y := by
      simp [g, smul_add]
    rwa [hlhs, hrhs] at hs
  obtain ⟨A, ⟨hA_add, δ, hδ, hA_bound⟩, hA_uniq⟩ :=
    theorem_2_6 C₁ C₂ hsep hcomp hv_half hv_half_bdd hpex hf0_bdd
  refine ⟨A, ⟨hA_add, δ * (1 / 2 : ℝ≥0), mul_pos hδ (by norm_num), fun x ↦ ?_⟩, ?_⟩
  · have h1 := (hA_bound x).1
    rwa [mul_smul]
  · rintro A' ⟨hA'_add, ρ', hρ', hA'_bound⟩
    have hmul : (2 * ρ') • ((1 / 2 : ℝ≥0) • v) = ρ' • v := by
      rw [← mul_smul]
      congr 1
      ring
    refine hA_uniq A' ⟨hA'_add, 2 * ρ', mul_pos (by norm_num) hρ', fun x ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul]
      exact hA'_bound x
    · exact pexiderHyersLimit_g_bound hpex (fun z ↦ by rw [hmul]; exact hA'_bound z) x
    · exact pexiderHyersLimit_h_bound hpex (fun z ↦ by rw [hmul]; exact hA'_bound z) x

/-- **Theorem 2.5 (`[NR2, Theorem 1]`):** Hyers–Ulam stability of additive Jensen operators in
locally convex cones. Under the hypotheses of Corollary 2.7, there exists a unique additive Jensen
operator `g : C₁ → C₂` (`g(x + y) = g(x) + g(y)` and `2 • g((1 / 2) • (x + y)) = g(x) + g(y)`) and
a positive scalar `γ : ℝ≥0` such that `g(x) ∈ (γ • v)(f(x))(γ • v)` for all `x : C₁`. -/
theorem theorem_2_5 (C₁ : LocallyConvexCone) (C₂ : FullLocallyConvexCone)
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    {v : C₂} (hv : v ∈ C₂.zeroNhds) (hv_bdd : IsConeBounded C₂.zeroNhds v)
    {f : C₁ → C₂}
    (hjensen : ∀ x y : C₁,
      (2 : ℝ≥0) • f ((1 / 2 : ℝ≥0) • (x + y)) ∈ symmConeNhds v (f x + f y))
    (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0)) :
    ∃! g : C₁ → C₂,
      (∀ x y : C₁, g (x + y) = g x + g y) ∧
      (∀ x y : C₁, (2 : ℝ≥0) • g ((1 / 2 : ℝ≥0) • (x + y)) = g x + g y) ∧
      ∃ γ : ℝ≥0, 0 < γ ∧ ∀ x : C₁, g x ∈ symmConeNhds (γ • v) (f x) := by
  obtain ⟨A, ⟨hA_add, γ, hγ, hA_bound⟩, hA_uniq⟩ :=
    corollary_2_7 C₁ C₂ hsep hcomp hv hv_bdd hjensen hf0_bdd
  have hA_jensen : ∀ x y : C₁, (2 : ℝ≥0) • A ((1 / 2 : ℝ≥0) • (x + y)) = A x + A y := by
    intro x y
    calc (2 : ℝ≥0) • A ((1 / 2 : ℝ≥0) • (x + y))
        = A ((1 / 2 : ℝ≥0) • (x + y)) + A ((1 / 2 : ℝ≥0) • (x + y)) := two_smul ℝ≥0 _
      _ = A ((1 / 2 : ℝ≥0) • (x + y) + (1 / 2 : ℝ≥0) • (x + y)) :=
          (hA_add _ _).symm
      _ = A (x + y) := by
          rw [← add_smul, add_halves, one_smul]
      _ = A x + A y := hA_add x y
  refine ⟨A, ⟨hA_add, hA_jensen, γ, hγ, hA_bound⟩, ?_⟩
  rintro g' ⟨hg'_add, _, γ', hγ', hg'_bound⟩
  exact hA_uniq g' ⟨hg'_add, γ', hγ', hg'_bound⟩

/-! ### 2. Linear Operator Stability (Corollary 2.8 and Theorem 2.4) -/

/-- **Corollary 2.8 (Modified version of `[NR1, Theorem 1]`):** If `f : C₁ → C₂` satisfies
`f(α • x + y) ∈ v(α • f(x) + f(y))v` for all `α > 0` in `ℝ≥0` and `x, y : C₁`,
with `v ∈ C₂.zeroNhds` bounded and `f(0)` bounded, then there exists a unique `ℝ≥0`-linear
operator `L : C₁ →ₗ[ℝ≥0] C₂` and a positive scalar `γ : ℝ≥0` such that
`L(x) ∈ (γ • v)(f(x))(γ • v)` for all `x : C₁`. -/
theorem corollary_2_8 (C₁ : LocallyConvexCone) (C₂ : FullLocallyConvexCone)
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    {v : C₂} (hv : v ∈ C₂.zeroNhds) (hv_bdd : IsConeBounded C₂.zeroNhds v)
    {f : C₁ → C₂}
    (hlin : ∀ (α : ℝ≥0) (x y : C₁), 0 < α →
      f (α • x + y) ∈ symmConeNhds v (α • f x + f y))
    (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0)) :
    ∃! L : C₁ →ₗ[ℝ≥0] C₂,
      ∃ γ : ℝ≥0, 0 < γ ∧ ∀ x : C₁, L x ∈ symmConeNhds (γ • v) (f x) := by
  have hpex1 : ∀ x y : C₁, f (x + y) ∈ symmConeNhds v (f x + f y) := by
    intro x y
    simpa [one_smul] using hlin 1 x y zero_lt_one
  obtain ⟨A, ⟨hA_add, δ, hδ, hA_bound⟩, hA_uniq⟩ :=
    theorem_2_6 C₁ C₂ hsep hcomp hv hv_bdd hpex1 hf0_bdd
  have hA0 : A 0 = 0 := by
    have hA0_add : A 0 + A 0 = A 0 := by
      simpa using (hA_add 0 0).symm
    have hA0_pow2 : ∀ n : ℕ, (2 ^ n) • A 0 = A 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_comm 2, mul_smul, two_smul, smul_add, ih, hA0_add]
    have hA0_bdd : IsConeBounded C₂.zeroNhds (A 0) :=
      isConeBounded_of_mem_symmConeNhds hf0_bdd
        (hv_bdd.smul C₂.isAbstractZeroNhds δ) (hA_bound 0).1
    have hinv2 : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0) ^ n)⁻¹) atTop (nhds 0) := by
      rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      push_cast
      have h2n : (N : ℝ) < (2 : ℝ) ^ n := by
        have hnat : N < 2 ^ n := lt_of_le_of_lt hn Nat.lt_two_pow_self
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
      rw [inv_lt_comm₀ hpos hε]
      exact lt_trans hN h2n
    refine hsep.eq_of_forall_mem_symmConeNhds C₂.isAbstractZeroNhds trivial trivial fun u hu ↦ ?_
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1
      (hA0_bdd.coneTendsto_smul_zero C₂.isAbstractZeroNhds hinv2 u hu)
    have hfix : ((2 : ℝ≥0) ^ n)⁻¹ • A 0 = A 0 := by
      have hp := hA0_pow2 n
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0 (2 ^ n) (A 0), Nat.cast_pow, Nat.cast_ofNat] at hp
      calc ((2 : ℝ≥0) ^ n)⁻¹ • A 0
          = ((2 : ℝ≥0) ^ n)⁻¹ • (((2 : ℝ≥0) ^ n) • A 0) := by rw [hp]
        _ = (((2 : ℝ≥0) ^ n)⁻¹ * (2 : ℝ≥0) ^ n) • A 0 := (mul_smul _ _ _).symm
        _ = A 0 := by rw [inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]
    have hmem : ((2 : ℝ≥0) ^ n)⁻¹ • A 0 ∈ symmConeNhds u 0 := hn n le_rfl
    rwa [hfix] at hmem
  have hA_smul : ∀ (α : ℝ≥0) (x : C₁), A (α • x) = α • A x := by
    intro α x
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ α) with rfl | hα
    · simp [hA0]
    · let gα : C₁ → C₂ := fun z ↦ α • f (α⁻¹ • z)
      have hpexα : ∀ z y : C₁, f (z + y) ∈ symmConeNhds v (gα z + f y) := by
        intro z y
        have h1 := hlin α (α⁻¹ • z) y hα
        rwa [← mul_smul, mul_inv_cancel₀ hα.ne', one_smul] at h1
      obtain ⟨ρ₀, _, hf0_lo⟩ := hf0_bdd.1 v hv
      obtain ⟨l₀, _, hf0_up⟩ := hf0_bdd.2 v hv
      let lam₀ : ℝ≥0 := max ρ₀ l₀
      have hf0_lam_up : f 0 ≤ lam₀ • v := by
        have hdiff : (lam₀ - l₀) • (0 : C₂) ≤ (lam₀ - l₀) • v :=
          IsPreorderedCone.smul_le_smul_of_nonneg (lam₀ - l₀) 0 v
            (le_of_lt (C₂.isAbstractZeroNhds.zero_lt v hv))
        rw [smul_zero] at hdiff
        have h1 : l₀ • v + (lam₀ - l₀) • v = lam₀ • v := by
          rw [← add_smul, add_tsub_cancel_of_le (le_max_right ρ₀ l₀)]
        have h2 := IsPreorderedCone.add_le_add_right 0 _ (l₀ • v) hdiff
        rw [zero_add, add_comm] at h2
        exact le_trans hf0_up (le_trans h2 (le_of_eq h1))
      have hf0_lam_lo : 0 ≤ f 0 + lam₀ • v := by
        have hdiff : (lam₀ - ρ₀) • (0 : C₂) ≤ (lam₀ - ρ₀) • v :=
          IsPreorderedCone.smul_le_smul_of_nonneg (lam₀ - ρ₀) 0 v
            (le_of_lt (C₂.isAbstractZeroNhds.zero_lt v hv))
        rw [smul_zero] at hdiff
        have h1 : ρ₀ • v + (lam₀ - ρ₀) • v = lam₀ • v := by
          rw [← add_smul, add_tsub_cancel_of_le (le_max_left ρ₀ l₀)]
        have h2 := IsPreorderedCone.add_le_add_right 0 _ (ρ₀ • v) hdiff
        rw [zero_add, add_comm] at h2
        have h3 := IsPreorderedCone.add_le_add_right _ _ (f 0) (le_trans h2 (le_of_eq h1))
        rw [add_comm _ (f 0), add_comm _ (f 0)] at h3
        exact le_trans hf0_lo h3
      let A' : C₁ → C₂ := fun z ↦ α • A (α⁻¹ • z)
      have hA'_add : ∀ z y : C₁, A' (z + y) = A' z + A' y := by
        intro z y
        simp [A', smul_add, hA_add]
      have hA'_bound : ∀ z : C₁,
          A' z ∈ symmConeNhds ((α * δ + (1 + lam₀)) • v) (f z) := by
        intro z
        have h1 : A' z ∈ symmConeNhds ((α * δ) • v) (gα z) := by
          have hs := smul_mem_symmConeNhds α (hA_bound (α⁻¹ • z)).1
          rwa [← mul_smul] at hs
        have h2 : gα z ∈ symmConeNhds ((1 + lam₀) • v) (f z) := by
          have hz0 := hpexα z 0
          rw [add_zero] at hz0
          rw [mem_symmConeNhds_iff] at hz0 ⊢
          have h1v : (1 + lam₀) • v = v + lam₀ • v := by rw [add_smul, one_smul]
          refine ⟨?_, ?_⟩
          · calc gα z = gα z + 0 := (add_zero _).symm
              _ ≤ gα z + (f 0 + lam₀ • v) :=
                  IsPreorderedCone.add_le_add (le_refl (gα z)) hf0_lam_lo
              _ = (gα z + f 0) + lam₀ • v := by ac_rfl
              _ ≤ (f z + v) + lam₀ • v :=
                  IsPreorderedCone.add_le_add_right _ _ (lam₀ • v) hz0.2
              _ = f z + (1 + lam₀) • v := by rw [h1v, add_assoc]
          · calc f z ≤ gα z + f 0 + v := hz0.1
              _ ≤ (gα z + lam₀ • v) + v :=
                  IsPreorderedCone.add_le_add_right _ _ v
                    (IsPreorderedCone.add_le_add (le_refl (gα z)) hf0_lam_up)
              _ = gα z + (1 + lam₀) • v := by
                  rw [h1v]
                  ac_rfl
        have htr := mem_symmConeNhds_trans h2 h1
        have hsum : (1 + lam₀) • v + (α * δ) • v = (α * δ + (1 + lam₀)) • v := by
          rw [← add_smul, add_comm]
        rwa [hsum] at htr
      have hA'_eq : A' = A := by
        have hA_eq := hA_uniq A ⟨hA_add, δ, hδ, hA_bound⟩
        have hA'_u := hA_uniq A'
          ⟨hA'_add, α * δ + (1 + lam₀), by positivity, fun z ↦
            ⟨hA'_bound z,
             pexiderHyersLimit_g_bound hpex1 hA'_bound z,
             pexiderHyersLimit_h_bound hpex1 hA'_bound z⟩⟩
        exact hA'_u.trans hA_eq.symm
      have heval := congrFun hA'_eq (α • x)
      simp only [A', ← mul_smul, inv_mul_cancel₀ hα.ne', one_smul] at heval
      exact heval.symm
  let L : C₁ →ₗ[ℝ≥0] C₂ :=
    { toFun := A
      map_add' := hA_add
      map_smul' := hA_smul }
  refine ⟨L, ⟨δ, hδ, fun x ↦ (hA_bound x).1⟩, ?_⟩
  rintro L' ⟨γ', hγ', hL'_bound⟩
  ext x
  have hL'_eq : (L' : C₁ → C₂) = A := by
    have hA_eq := hA_uniq A ⟨hA_add, δ, hδ, hA_bound⟩
    have hL'_u := hA_uniq L'
      ⟨fun a b ↦ L'.map_add a b, γ', hγ', fun z ↦
        ⟨hL'_bound z,
         pexiderHyersLimit_g_bound hpex1 hL'_bound z,
         pexiderHyersLimit_h_bound hpex1 hL'_bound z⟩⟩
    exact hL'_u.trans hA_eq.symm
  exact congrFun hL'_eq x

/-- **Theorem 2.4 (`[NR1, Theorem 1]`):** Sharp Hyers–Ulam stability of `ℝ≥0`-linear operators in
locally convex cones. Under the hypotheses of Corollary 2.8, there exists a unique `ℝ≥0`-linear
operator `ℓ : C₁ →ₗ[ℝ≥0] C₂` such that `ℓ(x) ∈ v(f(x))v` for all `x : C₁`. -/
theorem theorem_2_4 (C₁ : LocallyConvexCone) (C₂ : FullLocallyConvexCone)
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    {v : C₂} (hv : v ∈ C₂.zeroNhds) (hv_bdd : IsConeBounded C₂.zeroNhds v)
    {f : C₁ → C₂}
    (hlin : ∀ (α : ℝ≥0) (x y : C₁), 0 < α →
      f (α • x + y) ∈ symmConeNhds v (α • f x + f y))
    (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0)) :
    ∃! ℓ : C₁ →ₗ[ℝ≥0] C₂, ∀ x : C₁, ℓ x ∈ symmConeNhds v (f x) := by
  obtain ⟨L, ⟨γ, hγ, hL_bound⟩, hL_uniq⟩ :=
    corollary_2_8 C₁ C₂ hsep hcomp hv hv_bdd hlin hf0_bdd
  have hinv_nat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (nhds 0) := by
    rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    push_cast
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [inv_lt_comm₀ hpos hε]
    have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hL_eq_f : ∀ x : C₁, L x = f x := by
    intro x
    refine hsep.eq_of_forall_le_add C₂.isAbstractZeroNhds trivial trivial fun u hu ↦ ?_
    have hu2 : (1 / 2 : ℝ≥0) • u ∈ C₂.zeroNhds :=
      C₂.isAbstractZeroNhds.smul_mem u hu (1 / 2 : ℝ≥0) (by norm_num)
    have h2u : (1 / 2 : ℝ≥0) • u + (1 / 2 : ℝ≥0) • u = u := by
      rw [← add_smul]
      norm_num
    have hgv_bdd : IsConeBounded C₂.zeroNhds ((γ + 1) • v) :=
      hv_bdd.smul C₂.isAbstractZeroNhds (γ + 1)
    have hgv_conv := hgv_bdd.coneTendsto_smul_zero C₂.isAbstractZeroNhds hinv_nat _ hu2
    have hf0_conv := hf0_bdd.coneTendsto_smul_zero C₂.isAbstractZeroNhds hinv_nat _ hu2
    obtain ⟨n, hngv, hnf0⟩ := (hgv_conv.and hf0_conv).exists
    rw [mem_symmConeNhds_iff, zero_add] at hngv hnf0
    let c : ℝ≥0 := (n : ℝ≥0) + 1
    have hc : 0 < c := by positivity
    have hlin_c := hlin c x 0 hc
    rw [add_zero] at hlin_c
    have htr := mem_symmConeNhds_trans hlin_c (hL_bound (c • x))
    rw [L.map_smul c x] at htr
    have hsum_v : v + γ • v = (γ + 1) • v := by rw [add_comm, add_smul, one_smul]
    rw [hsum_v] at htr
    have hsc := smul_mem_symmConeNhds c⁻¹ htr
    rw [← mul_smul c⁻¹ c, inv_mul_cancel₀ hc.ne', one_smul, smul_add,
      ← mul_smul c⁻¹ c, inv_mul_cancel₀ hc.ne', one_smul] at hsc
    rw [mem_symmConeNhds_iff] at hsc
    set u' : C₂ := (1 / 2 : ℝ≥0) • u
    refine ⟨?_, ?_⟩
    · calc L x ≤ (f x + c⁻¹ • f 0) + c⁻¹ • ((γ + 1) • v) := hsc.1
        _ ≤ (f x + u') + u' :=
            IsPreorderedCone.add_le_add
              (IsPreorderedCone.add_le_add (le_refl (f x)) hnf0.1) hngv.1
        _ = f x + (u' + u') := add_assoc _ _ _
        _ = f x + u := by rw [h2u]
    · calc f x = 0 + f x := (zero_add _).symm
        _ ≤ (c⁻¹ • f 0 + u') + f x :=
            IsPreorderedCone.add_le_add_right 0 (c⁻¹ • f 0 + u') (f x) hnf0.2
        _ = (f x + c⁻¹ • f 0) + u' := by ac_rfl
        _ ≤ (L x + c⁻¹ • ((γ + 1) • v)) + u' :=
            IsPreorderedCone.add_le_add_right _ _ u' hsc.2
        _ ≤ (L x + u') + u' :=
            IsPreorderedCone.add_le_add_right _ _ u'
              (IsPreorderedCone.add_le_add (le_refl (L x)) hngv.1)
        _ = L x + (u' + u') := add_assoc _ _ _
        _ = L x + u := by rw [h2u]
  refine ⟨L, fun x ↦ ?_, fun ℓ' hℓ' ↦ hL_uniq ℓ' ⟨1, zero_lt_one, fun x ↦ by simpa using hℓ' x⟩⟩
  rw [hL_eq_f x]
  exact self_mem_symmConeNhds (le_of_lt (C₂.isAbstractZeroNhds.zero_lt v hv)) (f x)

/-! ### 3. Specializations to Extended Real Cones and Full uc-Cones (Corollaries 2.9 and 2.10) -/

/-- **Corollary 2.9 (Extended real cone `ℝ ∪ {+∞}`):** Specialization of Theorem 2.6 to
`FullLocallyConvexCone.extendedReal`. -/
theorem corollary_2_9_extendedReal (C₁ : LocallyConvexCone) {ε : ℝ} (hε : 0 < ε)
    {f g h : C₁ → ExtendedRealCone}
    (hpex : ∀ x y : C₁,
      f (x + y) ∈ symmConeNhds (ExtendedRealCone.some ε) (g x + h y))
    (hf0 : f 0 < ExtendedRealCone.top) :
    ∃! A : C₁ → ExtendedRealCone,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ x : C₁,
        A x ∈ symmConeNhds (ExtendedRealCone.some η) (f x) ∧
        A x ∈ symmConeNhds (ExtendedRealCone.some (ε + η)) (g x + h 0) ∧
        A x ∈ symmConeNhds (ExtendedRealCone.some (ε + η)) (h x + g 0) := by
  let εnn : ℝ≥0 := ⟨ε, le_of_lt hε⟩
  have hεnn : 0 < εnn := hε
  have hv_eq : ExtendedRealCone.some ε = εnn • ExtendedRealCone.some 1 := by
    rw [ExtendedRealCone.smul_some_of_pos hεnn 1, mul_one]
    rfl
  have hv_mem : ExtendedRealCone.some ε ∈ FullLocallyConvexCone.extendedReal.zeroNhds :=
    ⟨ε, hε, rfl⟩
  have hv_bdd : IsConeBounded FullLocallyConvexCone.extendedReal.zeroNhds
      (ExtendedRealCone.some ε) := by
    rw [hv_eq]
    exact IsUcCone.extendedReal.isConeBounded_generator.smul
      FullLocallyConvexCone.extendedReal.isAbstractZeroNhds εnn
  have hf0_bdd : IsConeBounded FullLocallyConvexCone.extendedReal.zeroNhds (f 0) := by
    refine (FullLocallyConvexCone.extendedReal.isConeBounded_iff (f 0)).2 ?_
    induction hf0_eq : f 0 using ExtendedRealCone.induction_on with
    | h_some r₀ =>
      rintro _ ⟨r, hr, rfl⟩
      let l : ℝ≥0 := ⟨max 1 (r₀ / r), le_trans zero_le_one (le_max_left _ _)⟩
      have hl : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨l, hl, ?_⟩
      have hle : ExtendedRealCone.some r₀ ≤ l • ExtendedRealCone.some r := by
        rw [ExtendedRealCone.smul_some_of_pos hl, ExtendedRealCone.some_le_some_iff]
        exact (div_le_iff₀ hr).1 (le_max_right _ _)
      exact hle
    | h_top =>
      rw [hf0_eq] at hf0
      exact False.elim (lt_irrefl _ hf0)
  obtain ⟨A₀, ⟨hA_add, δ, hδ, hA_bound⟩, hA_uniq⟩ :=
    theorem_2_6 C₁ FullLocallyConvexCone.extendedReal
      isSeparatedFullCone_extendedReal isSymmConeComplete_extendedReal
      hv_mem hv_bdd hpex hf0_bdd
  let A : C₁ → ExtendedRealCone := A₀
  have hA_add' : ∀ x y : C₁, A (x + y) = A x + A y := hA_add
  have hA_bound' : ∀ x : C₁,
      A x ∈ symmConeNhds (δ • ExtendedRealCone.some ε) (f x) ∧
      A x ∈ symmConeNhds ((1 + δ) • ExtendedRealCone.some ε) (g x + h 0) ∧
      A x ∈ symmConeNhds ((1 + δ) • ExtendedRealCone.some ε) (h x + g 0) := hA_bound
  refine ⟨A, ⟨hA_add', (δ : ℝ) * ε, mul_pos (NNReal.coe_pos.2 hδ) hε, fun x ↦ ?_⟩, ?_⟩
  · have hδ_eq : δ • ExtendedRealCone.some ε = ExtendedRealCone.some ((δ : ℝ) * ε) :=
      ExtendedRealCone.smul_some_of_pos hδ ε
    have h1δ_eq : (1 + δ) • ExtendedRealCone.some ε = ExtendedRealCone.some (ε + (δ : ℝ) * ε) := by
      rw [ExtendedRealCone.smul_some_of_pos (add_pos zero_lt_one hδ) ε]
      congr 1
      push_cast
      ring
    obtain ⟨h1, h2, h3⟩ := hA_bound' x
    rw [mem_symmConeNhds_iff] at h1 h2 h3 ⊢
    rw [hδ_eq] at h1
    rw [h1δ_eq] at h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro A' ⟨hA'_add, η', hη', hA'_bound⟩
    let δ' : ℝ≥0 := ⟨η' / ε, div_nonneg (le_of_lt hη') (le_of_lt hε)⟩
    have hδ' : 0 < δ' := div_pos hη' hε
    have hδ'_eq : δ' • ExtendedRealCone.some ε = ExtendedRealCone.some η' := by
      rw [ExtendedRealCone.smul_some_of_pos hδ' ε]
      congr 1
      change (η' / ε) * ε = η'
      exact div_mul_cancel₀ η' hε.ne'
    have h1δ'_eq : (1 + δ') • ExtendedRealCone.some ε = ExtendedRealCone.some (ε + η') := by
      rw [add_smul, one_smul, hδ'_eq, ExtendedRealCone.some_add_some]
    refine hA_uniq A' ⟨hA'_add, δ', hδ', fun x ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hA'_bound x
    have h1' : A' x ∈ symmConeNhds (δ' • ExtendedRealCone.some ε) (f x) := by
      rw [hδ'_eq]; exact h1
    have h2' : A' x ∈ symmConeNhds ((1 + δ') • ExtendedRealCone.some ε) (g x + h 0) := by
      rw [h1δ'_eq]; exact h2
    have h3' : A' x ∈ symmConeNhds ((1 + δ') • ExtendedRealCone.some ε) (h x + g 0) := by
      rw [h1δ'_eq]; exact h3
    exact ⟨h1', h2', h3'⟩

/-- **Corollary 2.9 (Extended nonnegative reals `ℝ≥0∞`):** Specialization of Theorem 2.6 to
`FullLocallyConvexCone.ennreal`. -/
theorem corollary_2_9_ennreal (C₁ : LocallyConvexCone) {ε : ℝ≥0} (hε : 0 < ε)
    {f g h : C₁ → ℝ≥0∞}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε : ℝ≥0∞) (g x + h y))
    (hf0 : f 0 < ⊤) :
    ∃! A : C₁ → ℝ≥0∞,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ η : ℝ≥0, 0 < η ∧ ∀ x : C₁,
        A x ∈ symmConeNhds (η : ℝ≥0∞) (f x) ∧
        A x ∈ symmConeNhds ((ε + η : ℝ≥0) : ℝ≥0∞) (g x + h 0) ∧
        A x ∈ symmConeNhds ((ε + η : ℝ≥0) : ℝ≥0∞) (h x + g 0) := by
  have hv_mem : (ε : ℝ≥0∞) ∈ FullLocallyConvexCone.ennreal.zeroNhds :=
    ⟨ENNReal.coe_pos.2 hε, ENNReal.coe_lt_top⟩
  have hv_bdd : IsConeBounded FullLocallyConvexCone.ennreal.zeroNhds (ε : ℝ≥0∞) := by
    have h1 : (ε : ℝ≥0∞) = ε • (1 : ℝ≥0∞) := by
      change (ε : ℝ≥0∞) = (ε : ℝ≥0∞) * 1
      rw [mul_one]
    rw [h1]
    exact IsUcCone.ennreal.isConeBounded_generator.smul
      FullLocallyConvexCone.ennreal.isAbstractZeroNhds ε
  have hf0_bdd : IsConeBounded FullLocallyConvexCone.ennreal.zeroNhds (f 0) := by
    refine (FullLocallyConvexCone.ennreal.isConeBounded_iff (f 0)).2 ?_
    intro (u : ℝ≥0∞) hu
    have hu_pos : 0 < u.toNNReal := ENNReal.toNNReal_pos hu.1.ne' hu.2.ne
    let l : ℝ≥0 := max 1 ((f 0).toNNReal / u.toNNReal)
    have hl : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨l, hl, ?_⟩
    have hle : f 0 ≤ (l : ℝ≥0∞) * u := by
      rw [← ENNReal.coe_toNNReal hf0.ne, ← ENNReal.coe_toNNReal hu.2.ne,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact (div_le_iff₀ hu_pos).1 (le_max_right _ _)
    exact hle
  obtain ⟨A₀, ⟨hA_add, δ, hδ, hA_bound⟩, hA_uniq⟩ :=
    theorem_2_6 C₁ FullLocallyConvexCone.ennreal
      isSeparatedFullCone_ennreal isSymmConeComplete_ennreal
      hv_mem hv_bdd hpex hf0_bdd
  let A : C₁ → ℝ≥0∞ := A₀
  have hA_add' : ∀ x y : C₁, A (x + y) = A x + A y := hA_add
  have hA_bound' : ∀ x : C₁,
      A x ∈ symmConeNhds (δ • (ε : ℝ≥0∞)) (f x) ∧
      A x ∈ symmConeNhds ((1 + δ) • (ε : ℝ≥0∞)) (g x + h 0) ∧
      A x ∈ symmConeNhds ((1 + δ) • (ε : ℝ≥0∞)) (h x + g 0) := hA_bound
  refine ⟨A, ⟨hA_add', δ * ε, mul_pos hδ hε, fun x ↦ ?_⟩, ?_⟩
  · have hδ_eq : δ • (ε : ℝ≥0∞) = ((δ * ε : ℝ≥0) : ℝ≥0∞) := by
      change (δ : ℝ≥0∞) * (ε : ℝ≥0∞) = ((δ * ε : ℝ≥0) : ℝ≥0∞)
      exact (@ENNReal.coe_mul δ ε).symm
    have h1δ_eq : (1 + δ) • (ε : ℝ≥0∞) = ((ε + δ * ε : ℝ≥0) : ℝ≥0∞) := by
      change ((1 + δ : ℝ≥0) : ℝ≥0∞) * (ε : ℝ≥0∞) = ((ε + δ * ε : ℝ≥0) : ℝ≥0∞)
      rw [← ENNReal.coe_mul]
      congr 1
      ring
    obtain ⟨h1, h2, h3⟩ := hA_bound' x
    rw [mem_symmConeNhds_iff] at h1 h2 h3 ⊢
    rw [hδ_eq] at h1
    rw [h1δ_eq] at h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro A' ⟨hA'_add, η', hη', hA'_bound⟩
    let δ' : ℝ≥0 := η' / ε
    have hδ' : 0 < δ' := div_pos hη' hε
    have hδ'_eq : δ' • (ε : ℝ≥0∞) = (η' : ℝ≥0∞) := by
      change ((η' / ε : ℝ≥0) : ℝ≥0∞) * (ε : ℝ≥0∞) = (η' : ℝ≥0∞)
      rw [← ENNReal.coe_mul, div_mul_cancel₀ η' hε.ne']
    have h1δ'_eq : (1 + δ') • (ε : ℝ≥0∞) = ((ε + η' : ℝ≥0) : ℝ≥0∞) := by
      rw [add_smul, one_smul, hδ'_eq, ENNReal.coe_add]
    refine hA_uniq A' ⟨hA'_add, δ', hδ', fun x ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hA'_bound x
    have h1' : A' x ∈ symmConeNhds (δ' • (ε : ℝ≥0∞)) (f x) := by
      rw [hδ'_eq]; exact h1
    have h2' : A' x ∈ symmConeNhds ((1 + δ') • (ε : ℝ≥0∞)) (g x + h 0) := by
      rw [h1δ'_eq]; exact h2
    have h3' : A' x ∈ symmConeNhds ((1 + δ') • (ε : ℝ≥0∞)) (h x + g 0) := by
      rw [h1δ'_eq]; exact h3
    exact ⟨h1', h2', h3'⟩

/-- **Corollary 2.10:** Specialization of Theorem 2.6 to a separated, sequentially symmetrically
complete full uc-cone `(C₂, v)`. -/
theorem corollary_2_10 (C₁ : LocallyConvexCone) (C₂ : FullLocallyConvexCone)
    (hsep : IsSeparatedFullCone C₂)
    (hcomp : IsSymmConeComplete C₂.zeroNhds Set.univ)
    {v : C₂} (huc : IsUcCone C₂.zeroNhds v)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {f g h : C₁ → C₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (lam • v) (g x + h y))
    (hf0_bdd : IsConeBounded C₂.zeroNhds (f 0)) :
    ∃! A : C₁ → C₂,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ μ : ℝ≥0, 0 < μ ∧ ∀ x : C₁,
        A x ∈ symmConeNhds (μ • v) (f x) ∧
        A x ∈ symmConeNhds ((lam + μ) • v) (g x + h 0) ∧
        A x ∈ symmConeNhds ((lam + μ) • v) (h x + g 0) := by
  have hlv_mem : lam • v ∈ C₂.zeroNhds := huc.mem_of_pos hlam
  have hlv_bdd : IsConeBounded C₂.zeroNhds (lam • v) := huc.isConeBounded_of_mem hlv_mem
  obtain ⟨A, ⟨hA_add, δ, hδ, hA_bound⟩, hA_uniq⟩ :=
    theorem_2_6 C₁ C₂ hsep hcomp hlv_mem hlv_bdd hpex hf0_bdd
  refine ⟨A, ⟨hA_add, δ * lam, mul_pos hδ hlam, fun x ↦ ?_⟩, ?_⟩
  · have h1 := (hA_bound x).1
    have h2 := (hA_bound x).2.1
    have h3 := (hA_bound x).2.2
    rw [mul_smul]
    have h1d : (1 + δ) * lam = lam + δ * lam := by ring
    rw [← mul_smul, h1d] at h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro A' ⟨hA'_add, μ', hμ', hA'_bound⟩
    let δ' : ℝ≥0 := μ' / lam
    have hδ' : 0 < δ' := div_pos hμ' hlam
    have hδ'_mul : δ' * lam = μ' := div_mul_cancel₀ μ' hlam.ne'
    have h1δ'_mul : (1 + δ') * lam = lam + μ' := by
      calc (1 + δ') * lam = lam + δ' * lam := by ring
        _ = lam + μ' := by rw [hδ'_mul]
    refine hA_uniq A' ⟨hA'_add, δ', hδ', fun x ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hA'_bound x
    rw [← mul_smul, hδ'_mul]
    rw [← mul_smul, h1δ'_mul]
    exact ⟨h1, h2, h3⟩

end Papers.arxiv_2504_07546
