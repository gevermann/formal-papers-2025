module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.DilationStructure
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer-Valued Periodic Tiling Conjecture in $\mathbb{Z}^2$ (`arXiv:2505.06757v1`)

This module formalizes Section 6 ("Integer-valued PTC in $\mathbb{Z}^2$") of Rachel Greenfeld
and Terence Tao, *Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`),
establishing Theorem 1.8: if
$f \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{c}}$ and
$g \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{p}}$ admit a bounded integer solution
$a \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})$ to $f * a = g$, then there also exists a periodic
solution $a_{\mathrm{p}} \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{p}}$ to
$f * a_{\mathrm{p}} = g$. Equivalently, `AddCommGroup.IntegerPeriodicTilingConjectureFor (ℤ × ℤ)`
holds. All declarations in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06757.ratRetractionReal_convFinsupp`, `convFinsupp_sum_left`,
  `convFinsupp_sum_right`, `convFinsupp_isRelPeriodic`: unbounded rational-valued convolution and
  periodicity helpers.
* `Papers.arxiv_2505_06757.iterDiffOp_dualVec_iterate_eq_zero`,
  `exists_polynomial_sub_mem_int_range_of_iterDiffOp_eq_zero`,
  `isLatticePeriodicFun_mod_one_of_iterDiffOp_eq_zero`: reduction of iterated planar difference
  relations modulo $1$ to one-dimensional difference polynomials over $\mathbb{Q}$ and full
  lattice periodicity modulo $1$.
* `Papers.arxiv_2505_06757.latticeParallelogram`, `isFundamentalDomain_latticeParallelogram`,
  `latticeStrip`, `sum_cosetSlice`: planar parallelogram fundamental domains
  $\Omega = \{a w + b w^* : a, b \in [q]\}$ and coset-slice decompositions.
* `Papers.arxiv_2505_06757.planar_integer_periodic_tiling`,
  `integerPeriodicTilingConjectureFor_planar`: Theorem 1.8 and its equivalence formulation.

## Source correspondence

* `ptc_variants.tex:293-294, 619-630`: `ratRetractionReal_convFinsupp`,
  `convFinsupp_sum_left`, `convFinsupp_sum_right`, `convFinsupp_isRelPeriodic`.
* `ptc_variants.tex:631-643`: `iterDiffOp_dualVec_iterate_eq_zero`,
  `exists_polynomial_sub_mem_int_range_of_iterDiffOp_eq_zero`,
  `isLatticePeriodicFun_mod_one_of_iterDiffOp_eq_zero`.
* `ptc_variants.tex:648-662`: `latticeParallelogram`,
  `isFundamentalDomain_latticeParallelogram`, `latticeStrip`, `sum_cosetSlice`.
* `ptc_variants.tex:293-294, 621-672`:
  `planar_integer_periodic_tiling`, `integerPeriodicTilingConjectureFor_planar`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

/-! ### 1. Unbounded Rational Convolution and Iterated Difference Helpers -/

/-- Applying `ratRetractionReal` commutes with convolution by a finitely supported integer-valued
function (`ptc_variants.tex:625-630, 646`). -/
lemma ratRetractionReal_convFinsupp {G : Type*} [AddCommGroup G]
    (f : G →₀ ℤ) (φ : G → ℝ) (x : G) :
    ratRetractionReal (convFinsupp (f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) φ x) =
      convFinsupp f (fun z ↦ ratRetractionReal (φ z)) x := by
  classical
  rw [convFinsupp_apply, map_sum, convFinsupp_apply,
    Finsupp.support_mapRange_of_injective Int.cast_zero f Int.cast_injective]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finsupp.mapRange_apply, smul_eq_mul, ← zsmul_eq_mul, map_zsmul]

/-- Left finite-sum distributivity for `convFinsupp`. -/
lemma convFinsupp_sum_left {G R M ι : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (s : Finset ι) (F : ι → G →₀ R) (a : G → M) :
    convFinsupp (∑ i ∈ s, F i) a = ∑ i ∈ s, convFinsupp (F i) a :=
  map_sum (⟨⟨(convFinsupp · a), convFinsupp_zero_left a⟩, (convFinsupp_add_left · · a)⟩ :
    (G →₀ R) →+ (G → M)) F s

/-- Right finite-sum distributivity for `convFinsupp`. -/
lemma convFinsupp_sum_right {G R M ι : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] (f : G →₀ R) (s : Finset ι) (A : ι → G → M) :
    convFinsupp f (∑ i ∈ s, A i) = ∑ i ∈ s, convFinsupp f (A i) :=
  map_sum (⟨⟨convFinsupp f, convFinsupp_zero_right f⟩, convFinsupp_add_right f⟩ :
    (G → M) →+ (G → M)) A s

/-- Convolution by $f : G \to_0 R$ preserves $\Gamma$-periodicity of $a : G \to M$. -/
lemma convFinsupp_isRelPeriodic {G R M : Type*} [AddCommGroup G] [Semiring R]
    [AddCommMonoid M] [Module R M] {Γ : AddSubgroup G} (f : G →₀ R) {a : G → M}
    (ha : IsRelPeriodic Γ a) :
    IsRelPeriodic Γ (convFinsupp f a) := by
  rw [isRelPeriodic_iff] at ha ⊢
  intro x γ hγ
  simp only [convFinsupp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show x + γ - y = (x - y) + γ by abel, ha (x - y) γ hγ]

private lemma diffOp_zero_right {G M : Type*} [AddCommGroup G] [AddCommGroup M] (h : G) :
    diffOp h (0 : G → M) = 0 := by
  ext x; simp

@[simp]
lemma iterDiffOp_zero_right {G M : Type*} [AddCommGroup G] [AddCommGroup M] (hs : List G) :
    iterDiffOp hs (0 : G → M) = 0 := by
  induction hs with
  | nil => rw [iterDiffOp_nil]
  | cons h tl ih => rw [iterDiffOp_cons, ih, diffOp_zero_right]

lemma iterDiffOp_add_right {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) (f₁ f₂ : G → M) :
    iterDiffOp hs (f₁ + f₂) = iterDiffOp hs f₁ + iterDiffOp hs f₂ := by
  induction hs with
  | nil => simp [iterDiffOp_nil]
  | cons h tl ih => rw [iterDiffOp_cons, ih, diffOp_add_right, iterDiffOp_cons, iterDiffOp_cons]

lemma iterDiffOp_neg_right {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) (f : G → M) :
    iterDiffOp hs (-f) = -iterDiffOp hs f := by
  induction hs with
  | nil => simp [iterDiffOp_nil]
  | cons h tl ih => rw [iterDiffOp_cons, ih, diffOp_neg_right, iterDiffOp_cons]

lemma iterDiffOp_sub_right {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) (f₁ f₂ : G → M) :
    iterDiffOp hs (f₁ - f₂) = iterDiffOp hs f₁ - iterDiffOp hs f₂ := by
  rw [sub_eq_add_neg, iterDiffOp_add_right, iterDiffOp_neg_right, sub_eq_add_neg]

lemma iterDiffOp_sum_right {G M ι : Type*} [AddCommGroup G] [AddCommGroup M]
    (hs : List G) (s : Finset ι) (F : ι → G → M) :
    iterDiffOp hs (∑ i ∈ s, F i) = ∑ i ∈ s, iterDiffOp hs (F i) :=
  map_sum (⟨⟨iterDiffOp hs, iterDiffOp_zero_right hs⟩, iterDiffOp_add_right hs⟩ :
    (G → M) →+ (G → M)) F s

/-- Single-step difference operator commutes with `iterDiffOp`. -/
lemma diffOp_iterDiffOp {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (h : G) (hs : List G) (f : G → M) :
    diffOp h (iterDiffOp hs f) = iterDiffOp hs (diffOp h f) := by
  induction hs with
  | nil => rw [iterDiffOp_nil, iterDiffOp_nil]
  | cons a tl ih => rw [iterDiffOp_cons, diffOp_comm, ih, iterDiffOp_cons]

/-- If `diffOp h f = 0` for some $h \in \mathrm{hs}$, then `iterDiffOp hs f = 0`. -/
lemma iterDiffOp_eq_zero_of_mem {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    {hs : List G} {h : G} (hh : h ∈ hs) {f : G → M} (hf : diffOp h f = 0) :
    iterDiffOp hs f = 0 := by
  induction hs with
  | nil => simp at hh
  | cons a tl ih =>
      rcases List.mem_cons.mp hh with rfl | htl
      · rw [iterDiffOp_cons, diffOp_iterDiffOp, hf, iterDiffOp_zero_right]
      · rw [iterDiffOp_cons, ih htl, diffOp_zero_right]

lemma iterDiffOp_replicate {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (l : ℕ) (h : G) (f : G → M) :
    iterDiffOp (List.replicate l h) f = (diffOp h)^[l] f := by
  induction l with
  | zero => rw [List.replicate_zero, iterDiffOp_nil, Function.iterate_zero_apply]
  | succ k ih => rw [List.replicate_succ, iterDiffOp_cons, ih, Function.iterate_succ_apply']

lemma diffOp_comp_addMonoidHom {G M N : Type*} [AddCommGroup G] [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (h : G) (f : G → M) :
    diffOp h (φ ∘ f) = φ ∘ diffOp h f := by
  ext x; simp [diffOp_apply, map_sub]

lemma iterDiffOp_comp_addMonoidHom {G M N : Type*} [AddCommGroup G] [AddCommGroup M]
    [AddCommGroup N] (φ : M →+ N) (hs : List G) (f : G → M) :
    iterDiffOp hs (φ ∘ f) = φ ∘ iterDiffOp hs f := by
  induction hs with
  | nil => rw [iterDiffOp_nil, iterDiffOp_nil]
  | cons h tl ih => rw [iterDiffOp_cons, ih, diffOp_comp_addMonoidHom, iterDiffOp_cons]

lemma diffOp_isDirPeriodic {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    {v : G} (h : G) {f : G → M} (hf : IsDirPeriodic v f) :
    IsDirPeriodic v (diffOp h f) := by
  rw [isDirPeriodic_iff] at hf ⊢
  intro x
  simp only [diffOp_apply]
  rw [add_right_comm x v h, hf (x + h), hf x]

lemma iterDiffOp_isDirPeriodic {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    {v : G} (hs : List G) {f : G → M} (hf : IsDirPeriodic v f) :
    IsDirPeriodic v (iterDiffOp hs f) := by
  induction hs with
  | nil => simpa [iterDiffOp_nil] using hf
  | cons h tl ih =>
      rw [iterDiffOp_cons]
      exact diffOp_isDirPeriodic h ih

/-! ### 2. Mod-1 Polynomial Lemma for Iterated Planar Difference Operators -/

private lemma iterDiffOp_append_map_zsmul_eq_zero {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (k : G → ℤ) (pre post : List G) (f : G → M)
    (h0 : iterDiffOp (pre ++ post) f = 0) :
    iterDiffOp (pre ++ post.map fun h ↦ k h • h) f = 0 := by
  induction post generalizing pre with
  | nil => simpa using h0
  | cons h tl ih =>
      have hp1 : (pre ++ h :: tl).Perm (h :: (pre ++ tl)) := List.perm_middle
      have hh0 : diffOp h (iterDiffOp (pre ++ tl) f) = 0 := by
        rwa [← iterDiffOp_cons, ← iterDiffOp_perm hp1]
      have hkh0 : diffOp (k h • h) (iterDiffOp (pre ++ tl) f) = 0 :=
        diffOp_eq_zero_iff.mpr ((diffOp_eq_zero_iff.mp hh0).zsmul (k h))
      have hp2 : ((pre ++ [k h • h]) ++ tl).Perm ((k h • h) :: (pre ++ tl)) := by
        rw [List.append_assoc, List.singleton_append]
        exact List.perm_middle
      have hnext : iterDiffOp ((pre ++ [k h • h]) ++ tl) f = 0 := by
        rw [iterDiffOp_perm hp2, iterDiffOp_cons, hkh0]
      have hres := ih (pre ++ [k h • h]) hnext
      simpa [List.append_assoc] using hres

/-- Scaling each shift in `hs` by an integer factor preserves annihilation under `iterDiffOp`. -/
theorem iterDiffOp_zsmul_eq_zero {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (k : G → ℤ) {hs : List G} {f : G → M} (hf : iterDiffOp hs f = 0) :
    iterDiffOp (hs.map fun h ↦ k h • h) f = 0 :=
  iterDiffOp_append_map_zsmul_eq_zero k [] hs f hf

private lemma diffOp_eq_of_sub_eq_zsmul {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    {v₀ u₁ u₂ : G} {c : ℤ} (hsub : u₁ - u₂ = c • v₀) {f : G → M} (hf : IsDirPeriodic v₀ f) :
    diffOp u₁ f = diffOp u₂ f := by
  ext x
  simp only [diffOp_apply]
  have hu : x + u₁ = (x + u₂) + c • v₀ := by
    rw [← sub_add_cancel u₁ u₂, hsub]
    abel
  rw [hu, (isDirPeriodic_iff.mp (hf.zsmul c)) (x + u₂)]

private lemma iterDiffOp_eq_of_forall₂ {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    {v₀ : G} {hs₁ hs₂ : List G}
    (hrel : List.Forall₂ (fun u₁ u₂ ↦ ∃ c : ℤ, u₁ - u₂ = c • v₀) hs₁ hs₂)
    {f : G → M} (hf : IsDirPeriodic v₀ f) :
    iterDiffOp hs₁ f = iterDiffOp hs₂ f := by
  induction hrel with
  | nil => rfl
  | @cons u₁ u₂ tl₁ tl₂ hu htl ih =>
      rcases hu with ⟨c, hc⟩
      rw [iterDiffOp_cons, iterDiffOp_cons, ih]
      exact diffOp_eq_of_sub_eq_zsmul hc (iterDiffOp_isDirPeriodic tl₂ hf)

/-- Iterated planar difference reduction (`ptc_variants.tex:634-639`): if $w_0 \in \mathbb{Z}^2$ is
primitive, $f : \mathbb{Z}^2 \to M$ is $(q_0 w_0)$-periodic for $q_0 \in \mathbb{N}$, and `hs` is a
list of shifts $h$ with $w_0 \wedge h \ne 0$ annihilating $f$ under `iterDiffOp hs`, then
$\partial_{Q w_0^*}^{|\mathrm{hs}|} f = 0$ for
$Q = q_0 \prod_{h \in \mathrm{hs}} |w_0 \wedge h|$. -/
theorem iterDiffOp_dualVec_iterate_eq_zero {M : Type*} [AddCommGroup M]
    {w₀ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀) {q₀ : ℕ}
    {hs : List (ℤ × ℤ)} (hhs : ∀ h ∈ hs, wedge w₀ h ≠ 0)
    {f : ℤ × ℤ → M} (hf_per : IsDirPeriodic (q₀ • w₀) f) (hf_diff : iterDiffOp hs f = 0) :
    (diffOp ((q₀ * (hs.map fun h ↦ (wedge w₀ h).natAbs).prod) • dualVec w₀))^[hs.length] f =
      0 := by
  let P : ℕ := (hs.map fun h ↦ (wedge w₀ h).natAbs).prod
  let Q : ℕ := q₀ * P
  let k : (ℤ × ℤ) → ℤ := fun h ↦
    Int.sign (wedge w₀ h) * ((P / (wedge w₀ h).natAbs : ℕ) : ℤ) * (q₀ : ℤ)
  have hscaled : iterDiffOp (hs.map fun h ↦ k h • h) f = 0 :=
    iterDiffOp_zsmul_eq_zero k hf_diff
  have hforall_aux : ∀ hs' : List (ℤ × ℤ),
      (∀ h ∈ hs', wedge w₀ h ≠ 0 ∧ (wedge w₀ h).natAbs ∣ P) →
      List.Forall₂ (fun u₁ u₂ ↦ ∃ c : ℤ, u₁ - u₂ = c • (q₀ • w₀))
        (hs'.map fun h ↦ k h • h) (List.replicate hs'.length (Q • dualVec w₀)) := by
    intro hs'
    induction hs' with
    | nil => intro _; exact List.Forall₂.nil
    | cons h tl ih =>
        intro htl
        refine List.Forall₂.cons ?_ (ih fun h' hh' ↦ htl h' (List.mem_cons_of_mem h hh'))
        obtain ⟨hne, hdvd⟩ := htl h List.mem_cons_self
        have hm_mul : (P / (wedge w₀ h).natAbs) * (wedge w₀ h).natAbs = P :=
          Nat.div_mul_cancel hdvd
        have hsign : Int.sign (wedge w₀ h) * wedge w₀ h = ((wedge w₀ h).natAbs : ℤ) := by
          rcases lt_trichotomy (wedge w₀ h) 0 with hlt | heq | hgt
          · rw [Int.sign_eq_neg_one_of_neg hlt, Int.ofNat_natAbs_of_nonpos hlt.le]; ring
          · exact absurd heq hne
          · rw [Int.sign_eq_one_of_pos hgt, Int.natAbs_of_nonneg hgt.le]; ring
        have hkw : k h * wedge w₀ h = (Q : ℤ) := by
          dsimp [k, Q]
          calc
            Int.sign (wedge w₀ h) * ((P / (wedge w₀ h).natAbs : ℕ) : ℤ) * (q₀ : ℤ) *
                wedge w₀ h
              = (q₀ : ℤ) * (((P / (wedge w₀ h).natAbs : ℕ) : ℤ) *
                  (Int.sign (wedge w₀ h) * wedge w₀ h)) := by ring
            _ = (q₀ : ℤ) * (((P / (wedge w₀ h).natAbs : ℕ) : ℤ) *
                  ((wedge w₀ h).natAbs : ℤ)) := by
                rw [hsign]
            _ = ((q₀ * P : ℕ) : ℤ) := by
                rw [← Nat.cast_mul, hm_mul, Nat.cast_mul]
        have hcramer := congrArg (k h • ·) (planar_cramer hw₀ h)
        dsimp only
        rw [smul_sub, smul_smul, smul_smul, hkw, Nat.cast_smul_eq_nsmul] at hcramer
        refine ⟨-(Int.sign (wedge w₀ h) * ((P / (wedge w₀ h).natAbs : ℕ) : ℤ) *
          wedge (dualVec w₀) h), ?_⟩
        rw [hcramer, sub_sub_cancel_left, ← neg_smul, ← Nat.cast_smul_eq_nsmul ℤ q₀ w₀, smul_smul]
        congr 1
        dsimp [k]
        ring
  have hforall := hforall_aux hs fun h hh ↦
    ⟨hhs h hh, List.dvd_prod (List.mem_map.mpr ⟨h, hh, rfl⟩)⟩
  rw [← iterDiffOp_replicate, ← iterDiffOp_eq_of_forall₂ hforall hf_per]
  exact hscaled

private noncomputable def ratToUnitCircle : ℚ →+ UnitAddCircle where
  toFun q := ((q : ℝ) : UnitAddCircle)
  map_zero' := by simp
  map_add' x y := by simp

private lemma ratToUnitCircle_apply (q : ℚ) :
    ratToUnitCircle q = ((q : ℝ) : UnitAddCircle) := rfl

private lemma ratToUnitCircle_eq_zero_iff (q : ℚ) :
    ratToUnitCircle q = 0 ↔ q ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rw [ratToUnitCircle_apply, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, Rat.cast_injective (α := ℝ) ?_⟩
    simpa using hn
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp⟩

private lemma exists_polynomial_diff_eq_aux :
    ∀ (n : ℕ) (Q : Polynomial ℚ), Q.natDegree ≤ n →
      ∃ P : Polynomial ℚ, P.comp (Polynomial.X + 1) - P = Q := by
  intro n
  induction n with
  | zero =>
      intro Q hQ
      refine ⟨Polynomial.C (Q.coeff 0) * Polynomial.X, ?_⟩
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← Polynomial.eq_C_of_natDegree_le_zero hQ]
      ring
  | succ k ih =>
      intro Q hQ
      by_cases hk : Q.natDegree ≤ k
      · exact ih Q hk
      · have hdeg : Q.natDegree = k + 1 := by omega
        set d : ℕ := k + 1
        set c : ℚ := Q.leadingCoeff
        set P₀ : Polynomial ℚ := Polynomial.C (c / ((d : ℚ) + 1)) * Polynomial.X ^ (d + 1)
        set R₀ : Polynomial ℚ := ∑ j ∈ Finset.range d,
          Polynomial.X ^ j * (1 : Polynomial ℚ) ^ (d + 1 - j) *
            ((Nat.choose (d + 1) j : ℕ) : Polynomial ℚ)
        have hbin : (Polynomial.X + 1 : Polynomial ℚ) ^ (d + 1) - Polynomial.X ^ (d + 1) =
            Polynomial.C ((d : ℚ) + 1) * Polynomial.X ^ d + R₀ := by
          have hpow := add_pow Polynomial.X (1 : Polynomial ℚ) (d + 1)
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
            Nat.cast_one, mul_one, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
            mul_one, Nat.choose_succ_self_right] at hpow
          have hchoose : ((d + 1 : ℕ) : Polynomial ℚ) = Polynomial.C ((d : ℚ) + 1) := by
            rw [← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ), Nat.cast_add, Nat.cast_one]
          rw [hpow, hchoose]
          dsimp [R₀]
          ring
        have hP₀_diff : P₀.comp (Polynomial.X + 1) - P₀ =
            Polynomial.C c * Polynomial.X ^ d + Polynomial.C (c / ((d : ℚ) + 1)) * R₀ := by
          dsimp [P₀]
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            ← mul_sub, hbin, mul_add, ← mul_assoc, ← map_mul]
          have hd_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
          rw [div_mul_cancel₀ c hd_ne]
        have hR₀_coeff : ∀ N : ℕ, k < N → R₀.coeff N = 0 := by
          intro N hN
          have hsum : (∑ j ∈ Finset.range d,
              Polynomial.X ^ j * (1 : Polynomial ℚ) ^ (d + 1 - j) *
                ((Nat.choose (d + 1) j : ℕ) : Polynomial ℚ)).coeff N =
              ∑ j ∈ Finset.range d,
                (Polynomial.X ^ j * (1 : Polynomial ℚ) ^ (d + 1 - j) *
                  ((Nat.choose (d + 1) j : ℕ) : Polynomial ℚ)).coeff N :=
            map_sum (Polynomial.lcoeff ℚ N) _ _
          change (∑ j ∈ Finset.range d,
            Polynomial.X ^ j * (1 : Polynomial ℚ) ^ (d + 1 - j) *
              ((Nat.choose (d + 1) j : ℕ) : Polynomial ℚ)).coeff N = 0
          rw [hsum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_lt : j < N := (Finset.mem_range.mp hj).trans_le hN
          rw [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
          split_ifs with h
          · exact absurd h hj_lt.ne'
          · exact zero_mul _
        have hrem_deg : (Q - (P₀.comp (Polynomial.X + 1) - P₀)).natDegree ≤ k := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [hP₀_diff, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, hR₀_coeff N hN, mul_zero, add_zero, Polynomial.coeff_X_pow]
          by_cases hNd : N = d
          · subst hNd
            split_ifs with h
            · rw [mul_one, ← hdeg, Polynomial.coeff_natDegree, sub_self]
            · exact absurd rfl h
          · have hQ_N : Q.coeff N = 0 :=
              Polynomial.natDegree_le_iff_coeff_eq_zero.mp hdeg.le N (by omega)
            split_ifs
            rw [mul_zero, hQ_N, sub_self]
        obtain ⟨P₁, hP₁⟩ := ih (Q - (P₀.comp (Polynomial.X + 1) - P₀)) hrem_deg
        refine ⟨P₀ + P₁, ?_⟩
        rw [Polynomial.add_comp]
        linear_combination hP₁

private lemma int_mem_range_of_diff_one_mem {r : ℤ → ℚ}
    (hr : ∀ m : ℤ, r (m + 1) - r m ∈ Set.range (Int.cast : ℤ → ℚ)) (m : ℤ) :
    r m - r 0 ∈ Set.range (Int.cast : ℤ → ℚ) := by
  induction m using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
      rcases ih with ⟨a, ha⟩
      rcases hr (k : ℤ) with ⟨b, hb⟩
      exact ⟨a + b, by push_cast; linarith⟩
  | pred k ih =>
      rcases ih with ⟨a, ha⟩
      rcases hr (-(k : ℤ) - 1) with ⟨b, hb⟩
      refine ⟨a - b, ?_⟩
      have hstep : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      rw [hstep] at hb
      push_cast
      linarith

/-- One-dimensional Mod-1 Polynomial Lemma (`ptc_variants.tex:639-641`): if
`v : ℤ → ℚ` satisfies $\partial_1^l (v \bmod 1) = 0$, then $v(m) \equiv P(m) \pmod{1}$ on
$\mathbb{Z}$ for some polynomial $P \in \mathbb{Q}[X]$. -/
theorem exists_polynomial_sub_mem_int_range_of_iterDiffOp_eq_zero :
    ∀ {l : ℕ} {v : ℤ → ℚ},
      (diffOp (1 : ℤ))^[l] (fun m : ℤ ↦ ((v m : ℝ) : UnitAddCircle)) = 0 →
      ∃ P : Polynomial ℚ, ∀ m : ℤ, P.eval (m : ℚ) - v m ∈ Set.range (Int.cast : ℤ → ℚ) := by
  intro l
  induction l with
  | zero =>
      intro v hv
      refine ⟨0, fun m ↦ ?_⟩
      have hm : ratToUnitCircle (-v m) = 0 := by
        have h0 := congrFun hv m
        simpa [ratToUnitCircle_apply] using h0
      rw [ratToUnitCircle_eq_zero_iff] at hm
      simpa using hm
  | succ k ih =>
      intro v hv
      have hcomp : diffOp (1 : ℤ) (fun m : ℤ ↦ ((v m : ℝ) : UnitAddCircle)) =
          fun m : ℤ ↦ (((diffOp (1 : ℤ) v m : ℚ) : ℝ) : UnitAddCircle) := by
        change diffOp (1 : ℤ) (ratToUnitCircle ∘ v) = ratToUnitCircle ∘ diffOp (1 : ℤ) v
        exact diffOp_comp_addMonoidHom ratToUnitCircle 1 v
      rw [Function.iterate_succ_apply, hcomp] at hv
      obtain ⟨Q, hQ⟩ := ih hv
      obtain ⟨P₀, hP₀⟩ := exists_polynomial_diff_eq_aux Q.natDegree Q le_rfl
      let r : ℤ → ℚ := fun m ↦ v m - P₀.eval (m : ℚ)
      have hr : ∀ m : ℤ, r (m + 1) - r m ∈ Set.range (Int.cast : ℤ → ℚ) := by
        intro m
        rcases hQ m with ⟨z, hz⟩
        refine ⟨-z, ?_⟩
        have hP₀m := congrArg (Polynomial.eval (m : ℚ)) hP₀
        rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one] at hP₀m
        dsimp [r]
        have hm1 : ((m + 1 : ℤ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
        rw [hm1]
        have hdv : diffOp (1 : ℤ) v m = v (m + 1) - v m := diffOp_apply 1 v m
        rw [hdv] at hz
        linarith
      refine ⟨P₀ + Polynomial.C (r 0), fun m ↦ ?_⟩
      rcases int_mem_range_of_diff_one_mem hr m with ⟨z, hz⟩
      refine ⟨-z, ?_⟩
      rw [Polynomial.eval_add, Polynomial.eval_C]
      dsimp [r] at hz ⊢
      linarith

/-- Clearing rational polynomial denominators (`ptc_variants.tex:641-642`): any `v : ℤ → ℚ`
annihilated modulo $1$ by $\partial_1^l$ is periodic modulo $1$ for some positive period $D$. -/
theorem exists_pos_nat_isDirPeriodic_mod_one_of_iterDiffOp_eq_zero
    {l : ℕ} {v : ℤ → ℚ}
    (hv : (diffOp (1 : ℤ))^[l] (fun m : ℤ ↦ ((v m : ℝ) : UnitAddCircle)) = 0) :
    ∃ D : ℕ, 0 < D ∧ IsDirPeriodic (D : ℤ) (fun m : ℤ ↦ ((v m : ℝ) : UnitAddCircle)) := by
  obtain ⟨P, hP⟩ := exists_polynomial_sub_mem_int_range_of_iterDiffOp_eq_zero hv
  let D : ℕ := ∏ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (P.coeff j).pos
  refine ⟨D, hD_pos, isDirPeriodic_iff.mpr fun m ↦ ?_⟩
  have hP_diff : P.eval ((m + (D : ℤ) : ℤ) : ℚ) - P.eval (m : ℚ) ∈
      Set.range (Int.cast : ℤ → ℚ) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * ((m + (D : ℤ) : ℤ) : ℚ) ^ j - P.coeff j * (m : ℚ) ^ j ∈
          Set.range (Int.cast : ℤ → ℚ) := by
      intro j hj
      obtain ⟨d', hd'⟩ : ((P.coeff j).den : ℤ) ∣ (D : ℤ) :=
        Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem (fun i ↦ (P.coeff i).den) hj)
      obtain ⟨t, ht⟩ : (D : ℤ) ∣ (m + (D : ℤ)) ^ j - m ^ j := by
        simpa [add_sub_cancel_left] using sub_dvd_pow_sub_pow (m + (D : ℤ)) m j
      refine ⟨(P.coeff j).num * d' * t, ?_⟩
      have hden_ne : ((P.coeff j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff j).den_nz
      have hq : ((m + (D : ℤ) : ℤ) : ℚ) ^ j - (m : ℚ) ^ j =
          (((P.coeff j).den : ℤ) * d' * t : ℤ) := by
        exact_mod_cast (by rw [← hd', ← ht] : (m + (D : ℤ)) ^ j - m ^ j =
          ((P.coeff j).den : ℤ) * d' * t)
      have hcoeff_mul : P.coeff j * ((P.coeff j).den : ℚ) = (P.coeff j).num := by
        have hrat := Rat.num_div_den (P.coeff j)
        conv_lhs => arg 1; rw [← hrat]
        exact div_mul_cancel₀ _ hden_ne
      symm
      calc P.coeff j * ((m + (D : ℤ) : ℤ) : ℚ) ^ j - P.coeff j * (m : ℚ) ^ j
          = P.coeff j * (((m + (D : ℤ) : ℤ) : ℚ) ^ j - (m : ℚ) ^ j) := by ring
        _ = P.coeff j * ((P.coeff j).den : ℚ) * ((d' * t : ℤ) : ℚ) := by
            rw [hq]; push_cast; ring
        _ = (((P.coeff j).num * d' * t : ℤ) : ℚ) := by
            rw [hcoeff_mul]; push_cast; ring
    clear hP
    have hsum_range : ∀ s : Finset ℕ,
        (∀ j ∈ s, P.coeff j * ((m + (D : ℤ) : ℤ) : ℚ) ^ j - P.coeff j * (m : ℚ) ^ j ∈
          Set.range (Int.cast : ℤ → ℚ)) →
        ∑ j ∈ s, (P.coeff j * ((m + (D : ℤ) : ℤ) : ℚ) ^ j - P.coeff j * (m : ℚ) ^ j) ∈
          Set.range (Int.cast : ℤ → ℚ) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          rcases hs a (Finset.mem_insert_self a s) with ⟨z₁, hz₁⟩
          rcases ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) with ⟨z₂, hz₂⟩
          exact ⟨z₁ + z₂, by rw [Int.cast_add, hz₁, hz₂]⟩
    exact hsum_range _ hterm
  have hv_diff : v (m + (D : ℤ)) - v m ∈ Set.range (Int.cast : ℤ → ℚ) := by
    rcases hP (m + (D : ℤ)) with ⟨a, ha⟩
    rcases hP m with ⟨b, hb⟩
    rcases hP_diff with ⟨c, hc⟩
    exact ⟨b + c - a, by push_cast; linarith⟩
  change ratToUnitCircle (v (m + (D : ℤ))) = ratToUnitCircle (v m)
  rw [← sub_eq_zero, ← map_sub]
  exact (ratToUnitCircle_eq_zero_iff _).mpr hv_diff

private lemma iterate_diffOp_slice {M : Type*} [AddCommGroup M]
    (d : ℤ × ℤ) (f : ℤ × ℤ → M) (x : ℤ × ℤ) :
    ∀ (k : ℕ) (m : ℤ),
      ((diffOp (1 : ℤ))^[k] (fun t : ℤ ↦ f (x + t • d))) m =
        ((diffOp d)^[k] f) (x + m • d) := by
  intro k
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', diffOp_apply, diffOp_apply,
        ih (m + 1), ih m, add_smul, one_smul, add_assoc]

/-- Planar Mod-1 Periodicity Lemma (`ptc_variants.tex:634-643`): if $w_0 \in \mathbb{Z}^2$ is
primitive, $u : \mathbb{Z}^2 \to \mathbb{Q}$ is $(q_0 w_0)$-periodic with $q_0 > 0$, and
$(u \bmod 1) : \mathbb{Z}^2 \to \mathbb{R}/\mathbb{Z}$ is annihilated by `iterDiffOp hs` for a
list `hs` of shifts $h$ satisfying $w_0 \wedge h \ne 0$, then $u \bmod 1$ is lattice-periodic on
$\mathbb{Z}^2$. -/
theorem isLatticePeriodicFun_mod_one_of_iterDiffOp_eq_zero
    {w₀ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀) {q₀ : ℕ} (hq₀ : 0 < q₀)
    {hs : List (ℤ × ℤ)} (hhs : ∀ h ∈ hs, wedge w₀ h ≠ 0)
    {u : ℤ × ℤ → ℚ} (hu_per : IsDirPeriodic (q₀ • w₀) u)
    (hu_diff : iterDiffOp hs (fun x ↦ ((u x : ℝ) : UnitAddCircle)) = 0) :
    AddCommGroup.IsLatticePeriodicFun (ℤ × ℤ) (fun x ↦ ((u x : ℝ) : UnitAddCircle)) := by
  classical
  let uMod1 : ℤ × ℤ → UnitAddCircle := fun x ↦ ((u x : ℝ) : UnitAddCircle)
  have huMod1_per : IsDirPeriodic (q₀ • w₀) uMod1 :=
    isDirPeriodic_iff.mpr fun x ↦ by dsimp [uMod1]; rw [isDirPeriodic_iff.mp hu_per x]
  let Q : ℕ := q₀ * (hs.map fun h ↦ (wedge w₀ h).natAbs).prod
  have hQ_pos : 0 < Q := Nat.mul_pos hq₀ <| List.prod_pos fun d hd ↦ by
    rcases List.mem_map.mp hd with ⟨h, hh, rfl⟩
    exact Int.natAbs_pos.mpr (hhs h hh)
  have hQ_iter : (diffOp (Q • dualVec w₀))^[hs.length] uMod1 = 0 :=
    iterDiffOp_dualVec_iterate_eq_zero hw₀ hhs huMod1_per hu_diff
  let Ωfin : Finset (ℤ × ℤ) :=
    (stdBox Q ×ˢ stdBox Q).image fun ab : ℤ × ℤ ↦ ab.1 • w₀ + ab.2 • dualVec w₀
  have hslice_per : ∀ ω ∈ Ωfin, ∃ Dω : ℕ, 0 < Dω ∧
      IsDirPeriodic (Dω : ℤ) (fun m : ℤ ↦ uMod1 (ω + m • (Q • dualVec w₀))) := by
    intro ω _
    refine exists_pos_nat_isDirPeriodic_mod_one_of_iterDiffOp_eq_zero (l := hs.length) ?_
    ext m
    rw [iterate_diffOp_slice (Q • dualVec w₀) uMod1 ω hs.length m, hQ_iter]
    rfl
  choose Dfn hDfn_pos hDfn_per using hslice_per
  let D : ℕ := ∏ ω ∈ Ωfin.attach, Dfn ω.1 ω.2
  have hD_pos : 0 < D := Finset.prod_pos fun ω _ ↦ hDfn_pos ω.1 ω.2
  have hQ_w₀ : IsDirPeriodic (Q • w₀) uMod1 := by
    rw [show Q • w₀ = ((hs.map fun h ↦ (wedge w₀ h).natAbs).prod) • (q₀ • w₀) by
      dsimp [Q]; rw [mul_comm, mul_nsmul']]
    exact huMod1_per.nsmul _
  have hDQ_dual : IsDirPeriodic ((D * Q) • dualVec w₀) uMod1 := by
    rw [isDirPeriodic_iff]
    intro y
    have hcr := planar_cramer hw₀ y
    let a : ℤ := -wedge (dualVec w₀) y
    let b : ℤ := wedge w₀ y
    have hy_ab : y = a • w₀ + b • dualVec w₀ := by
      dsimp [a, b]
      conv_lhs => rw [hcr]
      rw [neg_smul]
      abel
    have hbox := isFundamentalDomain_stdBox hQ_pos
    let ra : ℤ := fundDomProj hbox a
    let rb : ℤ := fundDomProj hbox b
    obtain ⟨qa, hqa⟩ := AddSubgroup.mem_zmultiples_iff.mp (sub_fundDomProj_mem hbox a)
    obtain ⟨qb, hqb⟩ := AddSubgroup.mem_zmultiples_iff.mp (sub_fundDomProj_mem hbox b)
    have ha_eq : a = ra + qa * (Q : ℤ) := by
      change qa * (Q : ℤ) = a - ra at hqa; linarith
    have hb_eq : b = rb + qb * (Q : ℤ) := by
      change qb * (Q : ℤ) = b - rb at hqb; linarith
    let ω : ℤ × ℤ := ra • w₀ + rb • dualVec w₀
    have hω_mem : ω ∈ Ωfin := Finset.mem_image.mpr ⟨(ra, rb), Finset.mem_product.mpr
      ⟨Finset.mem_coe.mp (fundDomProj_mem hbox a),
       Finset.mem_coe.mp (fundDomProj_mem hbox b)⟩, rfl⟩
    have hy_split : y = (ω + qb • (Q • dualVec w₀)) + qa • (Q • w₀) := by
      calc y = (ra + qa * (Q : ℤ)) • w₀ + (rb + qb * (Q : ℤ)) • dualVec w₀ := by
            rw [← ha_eq, ← hb_eq, hy_ab]
        _ = (ra • w₀ + rb • dualVec w₀ + qb • (Q • dualVec w₀)) + qa • (Q • w₀) := by
            rw [add_smul, add_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul,
              Nat.cast_smul_eq_nsmul]
            abel
    have hy_shift : y + (D * Q) • dualVec w₀ =
        (ω + (qb + (D : ℤ)) • (Q • dualVec w₀)) + qa • (Q • w₀) := by
      rw [hy_split, ← Nat.cast_smul_eq_nsmul ℤ (D * Q) (dualVec w₀), Nat.cast_mul,
        show ((D : ℤ) * (Q : ℤ)) • dualVec w₀ = (D : ℤ) • (Q • dualVec w₀) by
          rw [mul_smul, Nat.cast_smul_eq_nsmul ℤ Q (dualVec w₀)],
        add_smul]
      abel
    have hdvd : Dfn ω hω_mem ∣ D := Finset.dvd_prod_of_mem
      (fun t : {x // x ∈ Ωfin} ↦ Dfn t.1 t.2) (Finset.mem_attach Ωfin ⟨ω, hω_mem⟩)
    rcases hdvd with ⟨k, hk⟩
    have hper_D : IsDirPeriodic (D : ℤ) (fun m ↦ uMod1 (ω + m • (Q • dualVec w₀))) := by
      have h := (hDfn_per ω hω_mem).nsmul k
      rwa [nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ← hk] at h
    rw [hy_shift, hy_split, isDirPeriodic_iff.mp (hQ_w₀.zsmul qa) _,
      isDirPeriodic_iff.mp (hQ_w₀.zsmul qa) _]
    exact (isDirPeriodic_iff.mp hper_D) qb
  exact isLatticePeriodicFun_of_isDirPeriodic_planar hQ_pos (Nat.mul_pos hD_pos hQ_pos)
    (by rw [wedge_dualVec hw₀]; decide) hQ_w₀ hDQ_dual

/-! ### 3. Parallelogram Fundamental Domains and Coset Slices -/

/-- Planar parallelogram $\{a w + b w^* : a, b \in [q]\}$ associated to a primitive vector
$w \in \mathbb{Z}^2$ and modulus $q \in \mathbb{N}$ (`ptc_variants.tex:652`). -/
def latticeParallelogram (w : ℤ × ℤ) (q : ℕ) : Set (ℤ × ℤ) :=
  {z | ∃ a ∈ stdBox q, ∃ b ∈ stdBox q, z = a • w + b • dualVec w}

lemma latticeParallelogram_def (w : ℤ × ℤ) (q : ℕ) :
    latticeParallelogram w q = {z | ∃ a ∈ stdBox q, ∃ b ∈ stdBox q, z = a • w + b • dualVec w} := by
  rfl

@[simp, grind =]
lemma mem_latticeParallelogram_iff {w : ℤ × ℤ} {q : ℕ} {z : ℤ × ℤ} :
    z ∈ latticeParallelogram w q ↔ ∃ a ∈ stdBox q, ∃ b ∈ stdBox q, z = a • w + b • dualVec w := by
  rfl

private lemma wedge_basis_coords {w : ℤ × ℤ} (hw : IsPrimitivePlanar w) (a b : ℤ) :
    -wedge (dualVec w) (a • w + b • dualVec w) = a ∧
      wedge w (a • w + b • dualVec w) = b := by
  have hw1 : wedge w (dualVec w) = 1 := wedge_dualVec hw
  have hw2 : wedge (dualVec w) w = -1 := by rw [wedge_swap, hw1]
  refine ⟨?_, ?_⟩
  · rw [wedge_add_right, wedge_zsmul_right, wedge_zsmul_right, wedge_self, hw2]
    ring
  · rw [wedge_add_right, wedge_zsmul_right, wedge_zsmul_right, wedge_self, hw1]
    ring

private lemma mem_boxLatticeSubgroup_iff_wedge {w : ℤ × ℤ} (hw : IsPrimitivePlanar w)
    {q : ℕ+} {z : ℤ × ℤ} :
    z ∈ boxLatticeSubgroup q ↔ (q : ℤ) ∣ -wedge (dualVec w) z ∧ (q : ℤ) ∣ wedge w z := by
  rw [mem_boxLatticeSubgroup_iff]
  constructor
  · rintro ⟨hz1, hz2⟩
    refine ⟨dvd_neg.mpr ?_, ?_⟩ <;>
    · rw [wedge_def]
      exact dvd_sub (dvd_mul_of_dvd_right hz2 _) (dvd_mul_of_dvd_right hz1 _)
  · rintro ⟨ha, hb⟩
    have hcr := planar_cramer hw z
    have h1 : z.1 = wedge w z * (dualVec w).1 + (-wedge (dualVec w) z) * w.1 := by
      have := congrArg Prod.fst hcr; simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
      linarith
    have h2 : z.2 = wedge w z * (dualVec w).2 + (-wedge (dualVec w) z) * w.2 := by
      have := congrArg Prod.snd hcr; simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
      linarith
    exact ⟨h1 ▸ dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _),
      h2 ▸ dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)⟩

/-- For primitive $w \in \mathbb{Z}^2$ and $q > 0$, $\{a w + b w^* : a, b \in [q]\}$ is a
fundamental domain for $\mathbb{Z}^2 / q\mathbb{Z}^2$ (`ptc_variants.tex:651-652`). -/
theorem isFundamentalDomain_latticeParallelogram {w : ℤ × ℤ} (hw : IsPrimitivePlanar w)
    (q : ℕ+) :
    IsFundamentalDomain (boxLatticeSubgroup q) (latticeParallelogram w q) := by
  rw [isFundamentalDomain_iff]
  intro x
  have hbox := isFundamentalDomain_stdBox q.pos
  let a₀ : ℤ := fundDomProj hbox (-wedge (dualVec w) x)
  let b₀ : ℤ := fundDomProj hbox (wedge w x)
  have ha₀_mem : a₀ ∈ stdBox q := Finset.mem_coe.mp (fundDomProj_mem hbox (-wedge (dualVec w) x))
  have hb₀_mem : b₀ ∈ stdBox q := Finset.mem_coe.mp (fundDomProj_mem hbox (wedge w x))
  let ω₀ : ℤ × ℤ := a₀ • w + b₀ • dualVec w
  have hsub_coords : ∀ a b : ℤ,
      -wedge (dualVec w) (x - (a • w + b • dualVec w)) = (-wedge (dualVec w) x) - a ∧
        wedge w (x - (a • w + b • dualVec w)) = wedge w x - b := by
    intro a b
    have h1 := (wedge_basis_coords hw a b).1
    have h2 := (wedge_basis_coords hw a b).2
    have hneg (u v : ℤ × ℤ) : wedge u (-v) = -wedge u v := by simp [wedge_def]; ring
    rw [sub_eq_add_neg, wedge_add_right, wedge_add_right, hneg, hneg]
    constructor <;> linarith
  refine ⟨ω₀, ⟨mem_latticeParallelogram_iff.mpr ⟨a₀, ha₀_mem, b₀, hb₀_mem, rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨ka, hka⟩ :=
      AddSubgroup.mem_zmultiples_iff.mp (sub_fundDomProj_mem hbox (-wedge (dualVec w) x))
    obtain ⟨kb, hkb⟩ :=
      AddSubgroup.mem_zmultiples_iff.mp (sub_fundDomProj_mem hbox (wedge w x))
    rw [mem_boxLatticeSubgroup_iff_wedge hw, (hsub_coords a₀ b₀).1, (hsub_coords a₀ b₀).2]
    exact ⟨⟨ka, by change ka * (q : ℤ) = _ at hka; linarith⟩,
      ⟨kb, by change kb * (q : ℤ) = _ at hkb; linarith⟩⟩
  · rintro ω ⟨hω, hmem⟩
    rcases mem_latticeParallelogram_iff.mp hω with ⟨a, ha, b, hb, rfl⟩
    rw [mem_boxLatticeSubgroup_iff_wedge hw, (hsub_coords a b).1, (hsub_coords a b).2] at hmem
    rcases hmem with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
    have ha_eq : a₀ = a := (fundDomProj_eq_iff hbox).mpr
      ⟨Finset.mem_coe.mpr ha, AddSubgroup.mem_zmultiples_iff.mpr
        ⟨ka, by change ka * (q : ℤ) = _; linarith⟩⟩
    have hb_eq : b₀ = b := (fundDomProj_eq_iff hbox).mpr
      ⟨Finset.mem_coe.mpr hb, AddSubgroup.mem_zmultiples_iff.mpr
        ⟨kb, by change kb * (q : ℤ) = _; linarith⟩⟩
    rw [← ha_eq, ← hb_eq]

/-- Infinite strip $\Omega' = \{a w + b w^* : a \in \mathbb{Z}, b \in [q]\}$
(`ptc_variants.tex:653`). -/
def latticeStrip (w : ℤ × ℤ) (q : ℕ) : Set (ℤ × ℤ) :=
  {z | ∃ a : ℤ, ∃ b ∈ stdBox q, z = a • w + b • dualVec w}

lemma latticeStrip_def (w : ℤ × ℤ) (q : ℕ) :
    latticeStrip w q = {z | ∃ a : ℤ, ∃ b ∈ stdBox q, z = a • w + b • dualVec w} := by
  rfl

@[simp, grind =]
lemma mem_latticeStrip_iff {w : ℤ × ℤ} {q : ℕ} {z : ℤ × ℤ} :
    z ∈ latticeStrip w q ↔ ∃ a : ℤ, ∃ b ∈ stdBox q, z = a • w + b • dualVec w := by
  rfl

/-- If $\varphi$ is $(q w)$-periodic, its periodic extension off `latticeParallelogram w q`
agrees with $\varphi$ on the entire strip `latticeStrip w q` (`ptc_variants.tex:653`). -/
theorem eq_of_mem_latticeStrip {α : Type*} {w : ℤ × ℤ} (q : ℕ+)
    {φ : ℤ × ℤ → α} (hφ : IsDirPeriodic ((q : ℕ) • w) φ)
    (hΩ : IsFundamentalDomain (boxLatticeSubgroup q) (latticeParallelogram w q))
    {y : ℤ × ℤ} (hy : y ∈ latticeStrip w q) :
    (φ ∘ fundDomProj hΩ) y = φ y := by
  rcases mem_latticeStrip_iff.mp hy with ⟨a, b, hb, rfl⟩
  have hbox := isFundamentalDomain_stdBox q.pos
  let a' : ℤ := fundDomProj hbox a
  have ha' : a' ∈ stdBox q := Finset.mem_coe.mp (fundDomProj_mem hbox a)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (sub_fundDomProj_mem hbox a)
  have ha_eq : a = a' + k * (q : ℤ) := by
    change k * (q : ℤ) = a - a' at hk; linarith
  let ω : ℤ × ℤ := a' • w + b • dualVec w
  have hdiff : (a • w + b • dualVec w) - ω = (k * (q : ℤ)) • w := by
    dsimp [ω]
    rw [ha_eq, add_smul]
    abel
  have hmem : (a • w + b • dualVec w) - ω ∈ boxLatticeSubgroup q := by
    rw [hdiff, mem_boxLatticeSubgroup_iff]
    exact ⟨⟨k * w.1, by change (k * (q : ℤ)) * w.1 = _; ring⟩,
      ⟨k * w.2, by change (k * (q : ℤ)) * w.2 = _; ring⟩⟩
  have hproj : fundDomProj hΩ (a • w + b • dualVec w) = ω :=
    (fundDomProj_eq_iff hΩ).mpr
      ⟨mem_latticeParallelogram_iff.mpr ⟨a', ha', b, hb, rfl⟩, hmem⟩
  rw [Function.comp_apply, hproj]
  have hshift : a • w + b • dualVec w = ω + k • ((q : ℕ) • w) := by
    rw [← Nat.cast_smul_eq_nsmul ℤ (q : ℕ) w, smul_smul, ← hdiff]
    abel
  rw [hshift, (isDirPeriodic_iff.mp (hφ.zsmul k)) ω]

/-- Decomposition of $f : \mathbb{Z}^2 \to_0 R$ into its coset slices along $w$ indexed by the
finite image $(f.\mathrm{support}).\mathrm{image}(w \wedge \cdot)$. -/
theorem sum_cosetSlice {R : Type*} [Semiring R] {w : ℤ × ℤ} (hw : IsPrimitivePlanar w)
    (f : (ℤ × ℤ) →₀ R) :
    ∑ b ∈ f.support.image (wedge w), cosetSlice f w (b • dualVec w) = f := by
  classical
  ext y
  rw [Finset.sum_apply']
  by_cases hy : y ∈ f.support
  · have hmem : wedge w y ∈ f.support.image (wedge w) := Finset.mem_image_of_mem _ hy
    rw [Finset.sum_eq_single (wedge w y)]
    · rw [cosetSlice_apply]
      split_ifs with hno
      · rfl
      · exfalso
        apply hno
        refine ⟨-wedge (dualVec w) y, ?_⟩
        have hcr := planar_cramer hw y
        calc y - wedge w y • dualVec w
            = (wedge w y • dualVec w - wedge (dualVec w) y • w) - wedge w y • dualVec w := by
                rw [← hcr]
          _ = (-wedge (dualVec w) y) • w := by rw [neg_smul]; abel
    · intro b _ hne
      rw [cosetSlice_apply]
      split_ifs with hex
      · rcases hex with ⟨k, hk⟩
        have hwed := congrArg (wedge w) hk
        rw [sub_eq_add_neg, wedge_add_right, show wedge w (-(b • dualVec w)) =
            -b * wedge w (dualVec w) by
            rw [← neg_smul, wedge_zsmul_right, wedge_dualVec hw],
          wedge_zsmul_right, wedge_self, mul_zero, wedge_dualVec hw, mul_one] at hwed
        exact absurd (by linarith : b = wedge w y) hne
      · rfl
    · exact absurd hmem
  · have hf0 : f y = 0 := Finsupp.notMem_support_iff.mp hy
    rw [hf0]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [cosetSlice_apply]; split_ifs <;> simp [hf0]

/-! ### 4. Theorem 1.8: Periodicity of Integer Tilings in $\mathbb{Z}^2$ -/

private lemma boundedFun_finset_sum_apply {G R ι : Type*} [NormedAddCommGroup R]
    (s : Finset ι) (F : ι → BoundedFun G R) (x : G) :
    (∑ i ∈ s, F i : BoundedFun G R) x = ∑ i ∈ s, F i x :=
  map_sum (⟨⟨(· x), rfl⟩, fun _ _ ↦ rfl⟩ : BoundedFun G R →+ R) F s

private lemma isRelPeriodic_boxLatticeSubgroup_iff {α : Type*} {q : ℕ+} {g : ℤ × ℤ → α} :
    IsRelPeriodic (boxLatticeSubgroup q) g ↔
      ∀ x h : ℤ × ℤ, g (x + (q : ℕ) • h) = g x := by
  rw [isRelPeriodic_iff]
  constructor
  · intro hg x h
    refine hg x ((q : ℕ) • h) ?_
    rw [mem_boxLatticeSubgroup_iff]
    exact ⟨⟨h.1, rfl⟩, ⟨h.2, rfl⟩⟩
  · intro hg x γ hγ
    rcases (mem_boxLatticeSubgroup_iff.mp hγ) with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    have hγeq : γ = (q : ℕ) • (k₁, k₂) := Prod.ext hk₁ hk₂
    rw [hγeq]
    exact hg x (k₁, k₂)

/-- Theorem 1.8 (`\label{main-2}`, `ptc_variants.tex:293-294, 621-672`): for
$f \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{c}}$ and
$g \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{p}}$, if the convolution equation
$f * a = g$ has a bounded solution $a \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})$, then it also has
a lattice-periodic bounded solution
$a_{\mathrm{p}} \in \ell^\infty(\mathbb{Z}^2, \mathbb{Z})_{\mathrm{p}}$. -/
theorem planar_integer_periodic_tiling (f : (ℤ × ℤ) →₀ ℤ) {g : BoundedFun (ℤ × ℤ) ℤ}
    (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ) (a : BoundedFun (ℤ × ℤ) ℤ)
    (ha : convLp f a = g) :
    ∃ ap : BoundedFun (ℤ × ℤ) ℤ, ap ∈ periodicSubgroup (ℤ × ℤ) ℤ ∧ convLp f ap = g := by
  classical
  by_cases hf : f = 0
  · subst hf
    refine ⟨0, zero_mem _, ?_⟩
    rw [convLp_zero_left, ← ha, convLp_zero_left]
  obtain ⟨S, gQ, hgQ_per, hgTilde⟩ := exists_structuredSolution_rat f hf hg a ha
  let ψ : ℝ →ₗ[ℚ] ℚ := ratRetractionReal
  let φQ : (ℤ × ℤ) → (ℤ × ℤ) → ℚ := fun w x ↦ ψ (S.φ w x)
  have hapw : ∀ x : ℤ × ℤ, (a x : ℚ) = gQ x - ∑ w ∈ S.W, φQ w x := by
    intro x
    have hx := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ ψ (u x)) S.decomp
    rw [intToRealBoundedFun_apply, show ((a x : ℤ) : ℝ) = (((a x : ℤ) : ℚ) : ℝ) from by simp,
      show ψ (((a x : ℤ) : ℚ) : ℝ) = (a x : ℚ) from ratRetractionReal_ratCast _,
      lp.coeFn_sub, Pi.sub_apply, map_sub, hgTilde, ratToRealBoundedFun_apply,
      ratRetractionReal_ratCast, boundedFun_finset_sum_apply, map_sum] at hx
    exact hx
  have hφQ_ed : ∀ w ∈ S.W, EventuallyDivisible fun q ↦ IsDirPeriodic (q • w) (φQ w) := by
    intro w hw
    exact (S.φ_periodic w hw).mono fun q _ hq ↦ isDirPeriodic_iff.mpr fun x ↦ by
      dsimp [φQ]; rw [isDirPeriodic_iff.mp hq x]
  have hgQ_ed : EventuallyDivisible fun q ↦ ∀ x h : ℤ × ℤ, gQ (x + q • h) = gQ x :=
    isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp (mem_periodicSubgroup_iff.mp hgQ_per)
  have hmod1_ed : ∀ w₀ ∈ S.W, EventuallyDivisible fun q ↦ ∀ x h : ℤ × ℤ,
      ((φQ w₀ (x + q • h) : ℝ) : UnitAddCircle) = ((φQ w₀ x : ℝ) : UnitAddCircle) := by
    intro w₀ hw₀
    suffices hlat : AddCommGroup.IsLatticePeriodicFun (ℤ × ℤ)
        (fun x ↦ ((φQ w₀ x : ℝ) : UnitAddCircle)) from
      isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp hlat
    have hw₀_prim : IsPrimitivePlanar w₀ := (isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 w₀ hw₀
    obtain ⟨q_g, hq_g_pos, hq_g⟩ := eventuallyDivisible_iff.mp hgQ_ed
    obtain ⟨q₀, hq₀_pos, hq₀⟩ := eventuallyDivisible_iff.mp (hφQ_ed w₀ hw₀)
    have hother_ex : ∀ w ∈ S.W.erase w₀, ∃ q : ℕ, 0 < q ∧ IsDirPeriodic (q • w) (φQ w) := by
      intro w hw
      obtain ⟨q, hq, hqw⟩ := eventuallyDivisible_iff.mp (hφQ_ed w (Finset.mem_of_mem_erase hw))
      exact ⟨q, hq, hqw q hq dvd_rfl⟩
    choose qOther hqOther_pos hqOther_per using hother_ex
    let hg_shift : ℤ × ℤ := q_g • dualVec w₀
    let hs : List (ℤ × ℤ) :=
      hg_shift :: (S.W.erase w₀).attach.toList.map fun w ↦ qOther w.1 w.2 • w.1
    have hhs : ∀ h ∈ hs, wedge w₀ h ≠ 0 := by
      intro h hh
      rcases List.mem_cons.mp hh with rfl | htl
      · dsimp [hg_shift]
        rw [← Nat.cast_smul_eq_nsmul ℤ q_g _, wedge_zsmul_right, wedge_dualVec hw₀_prim, mul_one]
        exact Int.natCast_ne_zero.mpr hq_g_pos.ne'
      · rcases List.mem_map.mp htl with ⟨⟨w, hw⟩, _, rfl⟩
        rw [← Nat.cast_smul_eq_nsmul ℤ (qOther w hw) w, wedge_zsmul_right]
        exact mul_ne_zero (Int.natCast_ne_zero.mpr (hqOther_pos w hw).ne')
          ((isPlanarIndepPrimitiveSet_iff.mp S.W_indep).2 w₀ hw₀ w
            (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1.symm)
    have hdiff_mod1 : iterDiffOp hs (fun x ↦ ((φQ w₀ x : ℝ) : UnitAddCircle)) = 0 := by
      have hdecomp_mod1 : (fun x ↦ ((φQ w₀ x : ℝ) : UnitAddCircle)) =
          (fun x ↦ ((gQ x : ℝ) : UnitAddCircle)) -
            ∑ w ∈ S.W.erase w₀, (fun x ↦ ((φQ w x : ℝ) : UnitAddCircle)) := by
        ext x
        have hx := congrArg ratToUnitCircle (hapw x)
        have hax : ratToUnitCircle (a x : ℚ) = 0 :=
          (ratToUnitCircle_eq_zero_iff _).mpr ⟨a x, rfl⟩
        rw [hax, map_sub, map_sum, ← Finset.add_sum_erase S.W _ hw₀] at hx
        have hx' := eq_sub_of_add_eq (eq_of_sub_eq_zero hx.symm).symm
        simpa only [Pi.sub_apply, Finset.sum_apply, ratToUnitCircle_apply] using hx'
      rw [hdecomp_mod1, iterDiffOp_sub_right, iterDiffOp_sum_right]
      have hg_ann : iterDiffOp hs (fun x ↦ ((gQ x : ℝ) : UnitAddCircle)) = 0 := by
        refine iterDiffOp_eq_zero_of_mem (List.mem_cons_self) ?_
        rw [diffOp_eq_zero_iff, isDirPeriodic_iff]
        intro x
        dsimp [hg_shift]
        rw [hq_g q_g hq_g_pos dvd_rfl x (dualVec w₀)]
      have hw_ann : ∀ w ∈ S.W.erase w₀,
          iterDiffOp hs (fun x ↦ ((φQ w x : ℝ) : UnitAddCircle)) = 0 := by
        intro w hw
        have hmem : qOther w hw • w ∈ hs := List.mem_cons_of_mem _ <| List.mem_map.mpr
          ⟨⟨w, hw⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        refine iterDiffOp_eq_zero_of_mem hmem ?_
        rw [diffOp_eq_zero_iff, isDirPeriodic_iff]
        intro x
        rw [isDirPeriodic_iff.mp (hqOther_per w hw) x]
      rw [hg_ann, Finset.sum_eq_zero hw_ann, sub_zero]
    exact isLatticePeriodicFun_mod_one_of_iterDiffOp_eq_zero hw₀_prim hq₀_pos hhs
      (hq₀ q₀ hq₀_pos dvd_rfl) hdiff_mod1
  have hslice_ed : ∀ w₀ ∈ S.W, ∀ b ∈ f.support.image (wedge w₀), EventuallyDivisible fun q ↦
      ∀ x h : ℤ × ℤ,
        convFinsupp (cosetSlice f w₀ (b • dualVec w₀)) (φQ w₀) (x + q • h) =
          convFinsupp (cosetSlice f w₀ (b • dualVec w₀)) (φQ w₀) x := by
    intro w₀ hw₀ b _
    rw [← isLatticePeriodicFun_iff_eventuallyDivisible_nsmul]
    have hsl := S.slicing_lemma hg hw₀ (b • dualVec w₀)
    rw [mem_periodicSubgroup_iff] at hsl
    have hcomp := hsl.comp ψ
    have heq : ψ ∘ (convLp (cosetSlice (f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) w₀
        (b • dualVec w₀)) (S.φ w₀) : ℤ × ℤ → ℝ) =
        convFinsupp (cosetSlice f w₀ (b • dualVec w₀)) (φQ w₀) := by
      ext z
      rw [Function.comp_apply, convLp_def, cosetSlice_mapRange Int.cast Int.cast_zero f w₀]
      exact ratRetractionReal_convFinsupp (cosetSlice f w₀ (b • dualVec w₀)) (S.φ w₀) z
    rwa [heq] at hcomp
  have hall_ed : EventuallyDivisible fun q ↦
      (∀ x h : ℤ × ℤ, gQ (x + q • h) = gQ x) ∧
      (∀ w₀ ∈ S.W, IsDirPeriodic (q • w₀) (φQ w₀)) ∧
      (∀ w₀ ∈ S.W, ∀ x h : ℤ × ℤ,
        ((φQ w₀ (x + q • h) : ℝ) : UnitAddCircle) = ((φQ w₀ x : ℝ) : UnitAddCircle)) ∧
      (∀ w₀ ∈ S.W, ∀ b ∈ f.support.image (wedge w₀), ∀ x h : ℤ × ℤ,
        convFinsupp (cosetSlice f w₀ (b • dualVec w₀)) (φQ w₀) (x + q • h) =
          convFinsupp (cosetSlice f w₀ (b • dualVec w₀)) (φQ w₀) x) :=
    hgQ_ed.and <| (EventuallyDivisible.forall_finset S.W hφQ_ed).and <|
      (EventuallyDivisible.forall_finset S.W hmod1_ed).and <|
        EventuallyDivisible.forall_finset S.W fun w₀ hw₀ ↦
          EventuallyDivisible.forall_finset (f.support.image (wedge w₀)) (hslice_ed w₀ hw₀)
  obtain ⟨qNat, hqNat_pos, hqNat_all⟩ := eventuallyDivisible_iff.mp hall_ed
  obtain ⟨hq_gQ, hq_dir, hq_mod1, hq_slice⟩ := hqNat_all qNat hqNat_pos dvd_rfl
  let q : ℕ+ := ⟨qNat, hqNat_pos⟩
  let hΩ : ∀ w₀ ∈ S.W, IsFundamentalDomain (boxLatticeSubgroup q) (latticeParallelogram w₀ q) :=
    fun w₀ hw₀ ↦ isFundamentalDomain_latticeParallelogram
      ((isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 w₀ hw₀) q
  let φp : (ℤ × ℤ) → (ℤ × ℤ) → ℚ := fun w₀ ↦
    if hw₀ : w₀ ∈ S.W then φQ w₀ ∘ fundDomProj (hΩ w₀ hw₀) else 0
  have hφp_per : ∀ w₀ ∈ S.W, IsRelPeriodic (boxLatticeSubgroup q) (φp w₀) := by
    intro w₀ hw₀
    dsimp [φp]
    split_ifs
    exact (comp_fundDomProj_unique (hΩ w₀ hw₀) (φQ w₀)).1
  have hφp_mod1 : ∀ w₀ ∈ S.W, ∀ x : ℤ × ℤ,
      ((φp w₀ x : ℝ) : UnitAddCircle) = ((φQ w₀ x : ℝ) : UnitAddCircle) := by
    intro w₀ hw₀ x
    have hper_mod1 : IsRelPeriodic (boxLatticeSubgroup q)
        (fun z ↦ ((φQ w₀ z : ℝ) : UnitAddCircle)) :=
      isRelPeriodic_boxLatticeSubgroup_iff.mpr (hq_mod1 w₀ hw₀)
    have hdiff : x = fundDomProj (hΩ w₀ hw₀) x + (x - fundDomProj (hΩ w₀ hw₀) x) := by abel
    have hx_Q : ((φQ w₀ x : ℝ) : UnitAddCircle) =
        ((φQ w₀ (fundDomProj (hΩ w₀ hw₀) x) : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [hdiff]
      exact (isRelPeriodic_iff.mp hper_mod1) _ _ (sub_fundDomProj_mem (hΩ w₀ hw₀) x)
    dsimp [φp]
    split_ifs
    exact hx_Q.symm
  have hφp_conv : ∀ w₀ ∈ S.W, convFinsupp f (φp w₀) = convFinsupp f (φQ w₀) := by
    intro w₀ hw₀
    have hw₀_prim : IsPrimitivePlanar w₀ := (isPlanarIndepPrimitiveSet_iff.mp S.W_indep).1 w₀ hw₀
    rw [← sum_cosetSlice hw₀_prim f, convFinsupp_sum_left, convFinsupp_sum_left]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    let x₀ : ℤ × ℤ := b • dualVec w₀
    let sl := cosetSlice f w₀ x₀
    have hper_p : IsRelPeriodic (boxLatticeSubgroup q) (convFinsupp sl (φp w₀)) :=
      convFinsupp_isRelPeriodic sl (hφp_per w₀ hw₀)
    have hper_Q : IsRelPeriodic (boxLatticeSubgroup q) (convFinsupp sl (φQ w₀)) :=
      isRelPeriodic_boxLatticeSubgroup_iff.mpr (hq_slice w₀ hw₀ b hb)
    have hstrip : ∀ z ∈ latticeStrip w₀ q, convFinsupp sl (φp w₀) (x₀ + z) =
        convFinsupp sl (φQ w₀) (x₀ + z) := by
      rintro z ⟨c, d, hd, rfl⟩
      simp only [convFinsupp_apply]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_slice : sl y ≠ 0 := Finsupp.mem_support_iff.mp hy
      have hy_coset : ∃ k : ℤ, y - x₀ = k • w₀ := by
        by_contra hno
        apply hy_slice
        change cosetSlice f w₀ x₀ y = 0
        rw [cosetSlice_apply]
        split_ifs with hex
        · exact absurd hex hno
        · rfl
      rcases hy_coset with ⟨k, hk⟩
      have harg : (x₀ + (c • w₀ + d • dualVec w₀)) - y ∈ latticeStrip w₀ q := by
        refine mem_latticeStrip_iff.mpr ⟨c - k, d, hd, ?_⟩
        rw [sub_smul]
        have hy_eq : y = x₀ + k • w₀ := eq_add_of_sub_eq' hk
        rw [hy_eq]
        abel
      have hagree := eq_of_mem_latticeStrip q (hq_dir w₀ hw₀) (hΩ w₀ hw₀) harg
      dsimp [φp]
      split_ifs
      exact congrArg (sl y • ·) hagree
    ext z
    have hcr := planar_cramer hw₀_prim (z - x₀)
    let c : ℤ := -wedge (dualVec w₀) (z - x₀)
    let d : ℤ := wedge w₀ (z - x₀)
    have hbox := isFundamentalDomain_stdBox q.pos
    let rd : ℤ := fundDomProj hbox d
    have hrd_mem : rd ∈ stdBox q := Finset.mem_coe.mp (fundDomProj_mem hbox d)
    obtain ⟨qd, hqd⟩ := AddSubgroup.mem_zmultiples_iff.mp (sub_fundDomProj_mem hbox d)
    have hd_eq : d = rd + qd * (q : ℤ) := by
      change qd * (q : ℤ) = d - rd at hqd; linarith
    let z₀ : ℤ × ℤ := c • w₀ + rd • dualVec w₀
    have hz₀_mem : z₀ ∈ latticeStrip w₀ q := mem_latticeStrip_iff.mpr ⟨c, rd, hrd_mem, rfl⟩
    have hz_eq : z = (x₀ + z₀) + (qd * (q : ℤ)) • dualVec w₀ := by
      have hz_sub : z - x₀ = c • w₀ + d • dualVec w₀ := by
        dsimp [c, d]
        conv_lhs => rw [hcr]
        rw [neg_smul]
        abel
      calc z = x₀ + (z - x₀) := by abel
        _ = x₀ + (c • w₀ + (rd + qd * (q : ℤ)) • dualVec w₀) := by rw [hz_sub, hd_eq]
        _ = (x₀ + z₀) + (qd * (q : ℤ)) • dualVec w₀ := by
            dsimp [z₀]; rw [add_smul]; abel
    have hgam : (qd * (q : ℤ)) • dualVec w₀ ∈ boxLatticeSubgroup q := by
      rw [mem_boxLatticeSubgroup_iff]
      exact ⟨⟨qd * (dualVec w₀).1, by change (qd * (q : ℤ)) * (dualVec w₀).1 = _; ring⟩,
        ⟨qd * (dualVec w₀).2, by change (qd * (q : ℤ)) * (dualVec w₀).2 = _; ring⟩⟩
    rw [hz_eq, (isRelPeriodic_iff.mp hper_p) _ _ hgam, (isRelPeriodic_iff.mp hper_Q) _ _ hgam]
    exact hstrip z₀ hz₀_mem
  let apQ : ℤ × ℤ → ℚ := fun x ↦ gQ x - ∑ w ∈ S.W, φp w x
  have hapQ_int : ∀ x : ℤ × ℤ, apQ x ∈ Set.range (Int.cast : ℤ → ℚ) := by
    intro x
    rw [← ratToUnitCircle_eq_zero_iff]
    dsimp [apQ]
    rw [map_sub, map_sum, Finset.sum_congr rfl fun w hw ↦
        (by simpa [ratToUnitCircle_apply] using hφp_mod1 w hw x :
          ratToUnitCircle (φp w x) = ratToUnitCircle (φQ w x)),
      ← map_sum, ← map_sub, ← hapw x]
    exact (ratToUnitCircle_eq_zero_iff _).mpr ⟨a x, rfl⟩
  let apFun : ℤ × ℤ → ℤ := fun x ↦ (apQ x).num
  have hapFun_cast : ∀ x : ℤ × ℤ, (apFun x : ℚ) = apQ x := by
    intro x
    rcases hapQ_int x with ⟨z, hz⟩
    dsimp [apFun]
    rw [← hz, Rat.num_intCast]
  have hapFun_relPer : IsRelPeriodic (boxLatticeSubgroup q) apFun := by
    have hgQ_rel : IsRelPeriodic (boxLatticeSubgroup q) (gQ : ℤ × ℤ → ℚ) :=
      isRelPeriodic_boxLatticeSubgroup_iff.mpr hq_gQ
    have hapQ_rel : IsRelPeriodic (boxLatticeSubgroup q) apQ :=
      isRelPeriodic_iff.mpr fun x γ hγ ↦ by
      dsimp [apQ]
      rw [isRelPeriodic_iff.mp hgQ_rel x γ hγ,
        Finset.sum_congr rfl fun w hw ↦ isRelPeriodic_iff.mp (hφp_per w hw) x γ hγ]
    exact isRelPeriodic_iff.mpr fun x γ hγ ↦ Int.cast_injective (α := ℚ) <| by
      rw [hapFun_cast, hapFun_cast]
      exact isRelPeriodic_iff.mp hapQ_rel x γ hγ
  have hapFun_latPer : AddCommGroup.IsLatticePeriodicFun (ℤ × ℤ) apFun :=
    AddCommGroup.isLatticePeriodicFun_iff.mpr
      ⟨boxLatticeSubgroup q, inferInstance, isRelPeriodic_iff.mp hapFun_relPer⟩
  let ap : BoundedFun (ℤ × ℤ) ℤ := periodicToBoundedFun apFun hapFun_latPer
  refine ⟨ap, periodicToBoundedFun_mem_periodicSubgroup apFun hapFun_latPer, ?_⟩
  ext x
  apply Int.cast_injective (α := ℚ)
  have hlhs : ((convLp f ap x : ℤ) : ℚ) = convFinsupp f apQ x := by
    rw [convLp_apply, Int.cast_sum, convFinsupp_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Int.cast_mul, zsmul_eq_mul, periodicToBoundedFun_apply, hapFun_cast]
  have hrhs : ((g x : ℤ) : ℚ) = convFinsupp f (fun z ↦ gQ z - ∑ w ∈ S.W, φQ w z) x := by
    have hgx : g x = convLp f a x := (congrArg (fun u : BoundedFun (ℤ × ℤ) ℤ ↦ u x) ha).symm
    rw [hgx, convLp_apply, Int.cast_sum, convFinsupp_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Int.cast_mul, zsmul_eq_mul, hapw (x - y)]
  rw [hlhs, hrhs]
  change convFinsupp f (fun z ↦ gQ z - ∑ w ∈ S.W, φp w z) x =
    convFinsupp f (fun z ↦ gQ z - ∑ w ∈ S.W, φQ w z) x
  have hsum_fn : ∀ (F : (ℤ × ℤ) → (ℤ × ℤ) → ℚ),
      (fun z ↦ gQ z - ∑ w ∈ S.W, F w z) = (gQ : ℤ × ℤ → ℚ) - ∑ w ∈ S.W, F w := fun F ↦ by
    ext z; simp [Finset.sum_apply]
  rw [hsum_fn φp, hsum_fn φQ, convFinsupp_sub_right, convFinsupp_sub_right,
    convFinsupp_sum_right, convFinsupp_sum_right]
  simp only [Pi.sub_apply, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun w hw ↦ congrFun (hφp_conv w hw) x

/-- Planar integer periodic tiling (`\label{main-2}`, `ptc_variants.tex:293-294`):
`AddCommGroup.IntegerPeriodicTilingConjectureFor (ℤ × ℤ)` holds unconditionally. -/
theorem integerPeriodicTilingConjectureFor_planar :
    AddCommGroup.IntegerPeriodicTilingConjectureFor (ℤ × ℤ) := by
  rw [integerPeriodicTilingConjectureFor_iff_convLp]
  exact fun f g hg ⟨a, ha⟩ ↦ planar_integer_periodic_tiling f hg a ha

end Papers.arxiv_2505_06757
