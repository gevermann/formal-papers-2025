module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxing Xu, Minjia Shi, Patrick Sole, "The
   covering radius of Butson Hadamard codes for the homogeneous metric", arXiv:2508.12859,
   https://arxiv.org/abs/2508.12859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_12859/README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.LinearAlgebra.Matrix.ButsonHadamard

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Homogeneous Weight, and Covering Radius for Butson Hadamard Codes

Core definitions and foundational API for *The covering radius of Butson Hadamard codes for the
homogeneous metric* (`arXiv:2508.12859`, Section 2 and Definitions 1–4):
- Canonical recalls of Butson Hadamard matrices, bent / self-dual / conjugate self-dual bent
  vectors, and logarithmic phase maps from `PaperLib.LinearAlgebra.Matrix.ButsonHadamard`.
- Butson Hadamard row codes `butsonRowCode`, Butson Hadamard codes `butsonCode`, self-complementary
  codes `IsSelfComplementaryCode` (Definition 4), orthogonal-array strength `HasStrength`
  (Definition 3), and strength-2 codes `IsStrengthTwoCode`.
- Prime-power homogeneous weight (`primePowerHomogeneousWeight`, Section 2.2) and the general
  homogeneous weight on `ZMod q` (`homogeneousWeight`), together with its Constantinescu–Heise
  axiomatic characterization (`IsHomogeneousWeight`) and uniqueness.
- Vector homogeneous weight, homogeneous distance, point-to-code distance, and homogeneous covering
  radius (`homogeneousCoveringRadius`, Definition 2), plus scaling and Hamming-metric bridges.

## Main definitions

- `Papers.arxiv_2508_12859.butsonRowCode`, `Papers.arxiv_2508_12859.butsonCode`
- `Papers.arxiv_2508_12859.IsSelfComplementaryCode`, `Papers.arxiv_2508_12859.HasStrength`
- `Papers.arxiv_2508_12859.primePowerHomogeneousWeight`,
  `Papers.arxiv_2508_12859.IsHomogeneousWeight`, `Papers.arxiv_2508_12859.homogeneousWeight`
- `Papers.arxiv_2508_12859.vecHomogeneousWeight`, `Papers.arxiv_2508_12859.homogeneousDist`
- `Papers.arxiv_2508_12859.homogeneousDistToCode`,
  `Papers.arxiv_2508_12859.homogeneousCoveringRadius`
- `Papers.arxiv_2508_12859.codeTranslate`

## Main results

- `Papers.arxiv_2508_12859.ncard_butsonCode_eq`
- `Papers.arxiv_2508_12859.isStrengthTwoCode_butsonCode_of_prime`
- `Papers.arxiv_2508_12859.isHomogeneousWeight_homogeneousWeight`
- `Papers.arxiv_2508_12859.IsHomogeneousWeight.eq_homogeneousWeight`
- `Papers.arxiv_2508_12859.homogeneousWeight_primePow_eq`
- `Papers.arxiv_2508_12859.homogeneousCoveringRadius_prime_phi_eq_mul_coveringRadius`
-/

public section

namespace Papers.arxiv_2508_12859

open scoped BigOperators

/-! ### 1. Upstream Recalls, Butson Codes, Strength, and Self-Complementarity -/

/-- A Butson Hadamard matrix of order `|n|` and phase `q`, recalling
`Matrix.IsButsonHadamard` (`main.tex`, Section 2.1). -/
public abbrev IsButsonHadamard {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] (q : ℕ) (H : Matrix n n R) : Prop :=
  Matrix.IsButsonHadamard q H

/-- An `H`-bent vector of phase `q`, recalling `Matrix.IsBentVector`
(`main.tex`, Definition 1). -/
public abbrev IsBentVector {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop :=
  Matrix.IsBentVector q H x

/-- A self-dual `H`-bent vector of phase `q`, recalling `Matrix.IsSelfDualBentVector`
(`main.tex`, Definition 1). -/
public abbrev IsSelfDualBentVector {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop :=
  Matrix.IsSelfDualBentVector q H x

/-- A conjugate self-dual `H`-bent vector of phase `q`, recalling
`Matrix.IsConjSelfDualBentVector` (`main.tex`, Definition 1). -/
public abbrev IsConjSelfDualBentVector {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop :=
  Matrix.IsConjSelfDualBentVector q H x

/-- The row code `R_H` over `ZMod q` consisting of the rows of `Matrix.butsonLog q H`
(`main.tex`, Section 2.2). -/
noncomputable def butsonRowCode {m n : Type*} (q : ℕ) (H : Matrix m n ℂ) : Set (n → ZMod q) :=
  Set.range (Matrix.butsonLog q H)

/-- Membership characterization of `butsonRowCode`. -/
theorem mem_butsonRowCode {m n : Type*} {q : ℕ} {H : Matrix m n ℂ} {v : n → ZMod q} :
    v ∈ butsonRowCode q H ↔ ∃ i : m, Matrix.butsonLog q H i = v :=
  Iff.rfl

/-- The Butson Hadamard code `C_H = ⋃_{α ∈ ZMod q} (R_H + α • 1)` over `ZMod q`
(`main.tex`, Section 2.2). -/
noncomputable def butsonCode {m n : Type*} (q : ℕ) (H : Matrix m n ℂ) : Set (n → ZMod q) :=
  {v | ∃ r ∈ butsonRowCode q H, ∃ α : ZMod q, v = r + Function.const n α}

/-- Membership characterization of `butsonCode`. -/
theorem mem_butsonCode {m n : Type*} {q : ℕ} {H : Matrix m n ℂ} {v : n → ZMod q} :
    v ∈ butsonCode q H ↔
      ∃ i : m, ∃ α : ZMod q, Matrix.butsonLog q H i + Function.const n α = v := by
  constructor
  · rintro ⟨r, hr, α, rfl⟩
    obtain ⟨i, rfl⟩ := mem_butsonRowCode.mp hr
    exact ⟨i, α, rfl⟩
  · rintro ⟨i, α, rfl⟩
    exact ⟨Matrix.butsonLog q H i, mem_butsonRowCode.mpr ⟨i, rfl⟩, α, rfl⟩

/-- When the row index type `m` is nonempty, `butsonCode q H` is nonempty. -/
theorem butsonCode_nonempty {m n : Type*} [Nonempty m] (q : ℕ) (H : Matrix m n ℂ) :
    (butsonCode q H).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty m›
  exact ⟨Matrix.butsonLog q H i + Function.const n 0, mem_butsonCode.mpr ⟨i, 0, rfl⟩⟩

/-- A code `C ⊆ ι → R` is *self-complementary* (`main.tex`, Definition 4) if it is closed under
adding every constant word `Function.const ι ω`. -/
def IsSelfComplementaryCode {ι R : Type*} [Add R] (C : Set (ι → R)) : Prop :=
  ∀ c ∈ C, ∀ ω : R, Function.const ι ω + c ∈ C

/-- Every Butson code `butsonCode q H` is self-complementary. -/
theorem isSelfComplementaryCode_butsonCode {m n : Type*} (q : ℕ) (H : Matrix m n ℂ) :
    IsSelfComplementaryCode (butsonCode q H) := by
  intro v hv ω
  obtain ⟨i, α, rfl⟩ := mem_butsonCode.mp hv
  exact mem_butsonCode.mpr
    ⟨i, α + ω, by ext j; simp only [Pi.add_apply, Function.const_apply]; ring⟩

/-- A code `C ⊆ ι → α` has *strength `s`* (`main.tex`, Definition 3) when there exists a constant
`μ : ℕ` such that every `s`-subset of coordinates contains each `s`-tuple exactly `μ` times (with
finite fibers). -/
def HasStrength {ι α : Type*} (s : ℕ) (C : Set (ι → α)) : Prop :=
  ∃ μ : ℕ, ∀ ⦃T : Finset ι⦄, T.card = s → ∀ u : T → α,
    {x ∈ C | ∀ i : T, x i = u i}.Finite ∧ {x ∈ C | ∀ i : T, x i = u i}.ncard = μ

/-- Strength-2 characterization via pairs of distinct coordinates. -/
def IsStrengthTwoCode {ι R : Type*} [Fintype R] (C : Set (ι → R)) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ a b : R,
    {c ∈ C | c i = a ∧ c j = b}.ncard * Fintype.card R ^ 2 = C.ncard

/-- A self-complementary code is closed under adding any constant vector. -/
theorem IsSelfComplementaryCode.add_const_mem {ι R : Type*} [Add R] {C : Set (ι → R)}
    (hSC : IsSelfComplementaryCode C) {c : ι → R} (hc : c ∈ C) (ω : R) :
    Function.const ι ω + c ∈ C :=
  hSC c hc ω

/-- Each 2-coordinate marginal of a strength-2 code has size `|C| / |R|^2`. -/
theorem IsStrengthTwoCode.ncard_pair_mul {ι R : Type*} [Fintype R] {C : Set (ι → R)}
    (hS2 : IsStrengthTwoCode C) {i j : ι} (hij : i ≠ j) (a b : R) :
    {c ∈ C | c i = a ∧ c j = b}.ncard * Fintype.card R ^ 2 = C.ncard :=
  hS2 hij a b

/-- The additive translate `v + C = {v + c | c ∈ C}` of a code `C ⊆ ι → R`. -/
def codeTranslate {ι R : Type*} [Add R] (v : ι → R) (C : Set (ι → R)) : Set (ι → R) :=
  (fun c ↦ v + c) '' C

/-- Membership in `codeTranslate v C`. -/
@[simp]
theorem mem_codeTranslate {ι R : Type*} [Add R] {v u : ι → R} {C : Set (ι → R)} :
    u ∈ codeTranslate v C ↔ ∃ c ∈ C, v + c = u :=
  Iff.rfl

/-- Translating a code by `v` preserves cardinality over an additive group. -/
theorem ncard_codeTranslate {ι R : Type*} [AddGroup R] (v : ι → R) (C : Set (ι → R)) :
    (codeTranslate v C).ncard = C.ncard :=
  Set.ncard_image_of_injective C (add_right_injective v)

private lemma butsonLog_row_shift_inj {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {q : ℕ} {H : Matrix n n ℂ} (hH : H.IsButsonHadamard q) {i₁ i₂ : n} {α₁ α₂ : ZMod q}
    (heq : Matrix.butsonLog q H i₁ + Function.const n α₁ =
      Matrix.butsonLog q H i₂ + Function.const n α₂) :
    i₁ = i₂ ∧ α₁ = α₂ := by
  have : NeZero q := hH.neZero_phase
  have hi : i₁ = i₂ := by
    by_contra hne
    have hmul : ∀ j : n, H i₁ j * ZMod.stdAddChar α₁ = H i₂ j * ZMod.stdAddChar α₂ := fun j ↦ by
      have hj := congrArg (ZMod.stdAddChar (N := q)) (congrFun heq j)
      simpa [Matrix.butsonLog_apply, AddChar.map_add_eq_mul,
        Complex.stdAddChar_rootLog (hH.pow_eq_one i₁ j),
        Complex.stdAddChar_rootLog (hH.pow_eq_one i₂ j)] using hj
    have hsum : (∑ j : n, H i₁ j * star (H i₂ j)) * ZMod.stdAddChar α₁ =
        (∑ j : n, H i₂ j * star (H i₂ j)) * ZMod.stdAddChar α₂ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc H i₁ j * star (H i₂ j) * ZMod.stdAddChar α₁
          = (H i₁ j * ZMod.stdAddChar α₁) * star (H i₂ j) := by ring
        _ = H i₂ j * star (H i₂ j) * ZMod.stdAddChar α₂ := by rw [hmul j]; ring
    have hLHS : ∑ j : n, H i₁ j * star (H i₂ j) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hne] using
        congrFun (congrFun hH.isHadamard.mul_conjTranspose i₁) i₂
    have hRHS : ∑ j : n, H i₂ j * star (H i₂ j) = (Fintype.card n : ℂ) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hH.isHadamard.mul_conjTranspose i₂) i₂
    rw [hLHS, zero_mul, hRHS] at hsum
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ZMod.stdAddChar.val_isUnit α₂).ne_zero hsum.symm
  refine ⟨hi, ?_⟩
  subst hi
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hj₀ := congrFun heq j₀
  simp only [Pi.add_apply, Function.const_apply] at hj₀
  exact add_left_cancel hj₀

/-- Any `BH(n, q)` matrix over a nonempty finite index type `n` generates a Butson code of exact
cardinality `q * |n|`. -/
theorem ncard_butsonCode_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {q : ℕ} {H : Matrix n n ℂ} (hH : H.IsButsonHadamard q) :
    (butsonCode q H).ncard = q * Fintype.card n := by
  have : NeZero q := hH.neZero_phase
  let f : n × ZMod q → n → ZMod q := fun p ↦ Matrix.butsonLog q H p.1 + Function.const n p.2
  have hrange : Set.range f = butsonCode q H := by
    ext v; simp [f, mem_butsonCode]
  have hinj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (butsonLog_row_shift_inj hH h).1 (butsonLog_row_shift_inj hH h).2
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    ZMod.card, mul_comm]

private lemma ncard_filter_coord_sum {ι R : Type*} [Finite ι] [Fintype R] (C : Set (ι → R))
    (i : ι) : ∑ a : R, {c ∈ C | c i = a}.ncard = C.ncard := by
  classical
  have hfin := Set.toFinite C
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun c : ι → R ↦ c i)
    (s := hfin.toFinset) (t := (Finset.univ : Finset R)) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset, hfib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show {c ∈ (hfin.toFinset : Set (ι → R)) | c i = a} =
      ((hfin.toFinset.filter fun c ↦ c i = a) : Set (ι → R)) by ext c; simp, Set.ncard_coe_finset]

private lemma ncard_filter_pair_sum {ι R : Type*} [Finite ι] [Fintype R] (C : Set (ι → R))
    (i j : ι) : ∑ p : R × R, {c ∈ C | c i = p.1 ∧ c j = p.2}.ncard = C.ncard := by
  classical
  have hfin := Set.toFinite C
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun c : ι → R ↦ (c i, c j))
    (s := hfin.toFinset) (t := (Finset.univ : Finset (R × R))) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset, hfib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show {c ∈ (hfin.toFinset : Set (ι → R)) | c i = p.1 ∧ c j = p.2} =
      ((hfin.toFinset.filter fun c ↦ (c i, c j) = p) : Set (ι → R)) by ext c; simp [Prod.ext_iff],
    Set.ncard_coe_finset]

/-- A finite code `C ⊆ ι → R` satisfies `IsStrengthTwoCode C` iff all 2-coordinate marginals for
distinct coordinates `i ≠ j` are independent of `(a, b) : R × R`. -/
theorem isStrengthTwoCode_iff_forall_eq {ι R : Type*} [Finite ι] [Fintype R]
    {C : Set (ι → R)} :
    IsStrengthTwoCode C ↔
      ∀ i j : ι, i ≠ j → ∀ a₁ b₁ a₂ b₂ : R,
        {c ∈ C | c i = a₁ ∧ c j = b₁}.ncard = {c ∈ C | c i = a₂ ∧ c j = b₂}.ncard := by
  constructor
  · intro h i j hij a₁ b₁ a₂ b₂
    exact Nat.mul_right_cancel (pow_pos (Fintype.card_pos_iff.mpr ⟨a₁⟩) 2)
      ((h hij a₁ b₁).trans (h hij a₂ b₂).symm)
  · intro h i j hij a b
    have hsum := ncard_filter_pair_sum C i j
    simp_rw [fun p : R × R ↦ h i j hij p.1 p.2 a b, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul, ← sq] at hsum
    linarith

/-- For any self-complementary code `C` over a finite additive commutative group `R`, every
single-coordinate marginal `{c ∈ C | c i = a}` has size `|C| / |R|`. -/
theorem ncard_filter_coord_eq_of_isSelfComplementary {ι R : Type*} [AddCommGroup R]
    [Fintype R] [Finite ι] {C : Set (ι → R)} (hSC : IsSelfComplementaryCode C)
    (i : ι) (a : R) :
    {c ∈ C | c i = a}.ncard * Fintype.card R = C.ncard := by
  have heq : ∀ b : R, {c ∈ C | c i = b}.ncard = {c ∈ C | c i = a}.ncard := fun b ↦
    Set.ncard_congr (fun c _ ↦ Function.const ι (a - b) + c)
      (fun c hc ↦ ⟨hSC c hc.1 (a - b), by simp [hc.2]⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun d hd ↦ ⟨Function.const ι (b - a) + d, ⟨hSC d hd.1 (b - a), by simp [hd.2]⟩,
        by ext k; simp [← add_assoc]⟩)
  have hsum := ncard_filter_coord_sum C i
  simp_rw [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  linarith

private lemma stdAddChar_sub_eq_star_mul {k : ℕ} [NeZero k] {z₁ z₂ : ℂ}
    (hz₁ : z₁ ^ k = 1) (hz₂ : z₂ ^ k = 1) :
    ZMod.stdAddChar (Complex.rootLog k z₂ - Complex.rootLog k z₁) = star z₁ * z₂ := by
  rw [sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    Complex.stdAddChar_rootLog hz₁, Complex.stdAddChar_rootLog hz₂,
    Complex.star_eq_inv_of_pow_eq_one (NeZero.ne k) hz₁]

/-- At prime phase order `p`, the Butson code `butsonCode p H` of any `BH(n, p)` matrix over a
nonempty finite index type `n` has strength `2`. -/
theorem isStrengthTwoCode_butsonCode_of_prime {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {p : ℕ} [NeZero p] (hp : p.Prime) {H : Matrix n n ℂ} (hH : H.IsButsonHadamard p) :
    IsStrengthTwoCode (butsonCode p H) := by
  rw [isStrengthTwoCode_iff_forall_eq]
  intro i j hij a₁ b₁ a₂ b₂
  let N : ZMod p → ℕ := fun d ↦
    (Finset.univ.filter fun r : n ↦ Matrix.butsonLog p H r j - Matrix.butsonLog p H r i = d).card
  have hcard_eq : ∀ a b : ZMod p,
      {c ∈ butsonCode p H | c i = a ∧ c j = b}.ncard = N (b - a) := fun a b ↦ by
    refine (Set.ncard_congr
      (fun r _ ↦ Matrix.butsonLog p H r + Function.const n (a - Matrix.butsonLog p H r i))
      (fun r hr ↦ by
        have hr' : Matrix.butsonLog p H r j - Matrix.butsonLog p H r i = b - a := by simpa using hr
        exact ⟨mem_butsonCode.mpr ⟨r, a - Matrix.butsonLog p H r i, rfl⟩, by simp,
          by change Matrix.butsonLog p H r j + (a - Matrix.butsonLog p H r i) = b
             linear_combination hr'⟩)
      (fun _ _ _ _ h ↦ (butsonLog_row_shift_inj hH h).1)
      (fun c hc ↦ by
        obtain ⟨r, α, rfl⟩ := mem_butsonCode.mp hc.1
        have hα : α = a - Matrix.butsonLog p H r i := eq_sub_of_add_eq' hc.2.1
        subst hα; refine ⟨r, ?_, rfl⟩
        simpa [Finset.mem_coe, Finset.mem_filter] using
          show Matrix.butsonLog p H r j - Matrix.butsonLog p H r i = b - a by
            have hcj : Matrix.butsonLog p H r j + (a - Matrix.butsonLog p H r i) = b := hc.2.2
            linear_combination hcj)).symm.trans (Set.ncard_coe_finset _)
  have horth : ∑ r : n, star (H r i) * H r j = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hij] using
      congrFun (congrFun hH.isHadamard.conjTranspose_mul i) j
  have hsum_zmod : ∑ d : ZMod p, (N d : ℂ) * ZMod.stdAddChar d = 0 := by
    have hchar : ∀ r : n,
        star (H r i) * H r j =
          ZMod.stdAddChar (Matrix.butsonLog p H r j - Matrix.butsonLog p H r i) := fun r ↦ by
      rw [Matrix.butsonLog_apply, Matrix.butsonLog_apply]
      exact (stdAddChar_sub_eq_star_mul (hH.pow_eq_one r i) (hH.pow_eq_one r j)).symm
    simp_rw [hchar] at horth
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod p)))
      (g := fun r : n ↦ Matrix.butsonLog p H r j - Matrix.butsonLog p H r i)
      (fun _ _ ↦ Finset.mem_univ _)] at horth
    rw [← horth]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2],
      Finset.sum_const, nsmul_eq_mul]
  have hsum_fin :
      ∑ k : Fin p, ((N (k : ZMod p) : ℚ) : ℂ) * Complex.zetaRoot p ^ k.val = 0 := by
    have heq : ∑ k : Fin p, ((N (k : ZMod p) : ℚ) : ℂ) * Complex.zetaRoot p ^ k.val =
        ∑ d : ZMod p, (N d : ℂ) * ZMod.stdAddChar d :=
      Finset.sum_bij (fun k _ ↦ (k : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ hk ↦ Fin.ext (by
          have h1 := congrArg ZMod.val hk
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.2,
            Nat.mod_eq_of_lt k₂.2] at h1))
        (fun d _ ↦ ⟨⟨d.val, ZMod.val_lt d⟩, Finset.mem_univ _, ZMod.natCast_zmod_val d⟩)
        (fun k _ ↦ by rw [Complex.zetaRoot_pow_nat_eq_stdAddChar]; simp)
    rw [heq, hsum_zmod]
  have hconst := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq hp
    (Complex.isPrimitiveRoot_zetaRoot hp.ne_zero) (fun k : Fin p ↦ (N (k : ZMod p) : ℚ))).mp
    hsum_fin
  have hN_eq : ∀ d₁ d₂ : ZMod p, N d₁ = N d₂ := fun d₁ d₂ ↦ by
    have hnat : N ((d₁.val : ℕ) : ZMod p) = N ((d₂.val : ℕ) : ZMod p) :=
      Nat.cast_injective (hconst ⟨d₁.val, ZMod.val_lt d₁⟩ ⟨d₂.val, ZMod.val_lt d₂⟩)
    simpa [ZMod.natCast_zmod_val] using hnat
  rw [hcard_eq, hcard_eq]
  exact hN_eq (b₁ - a₁) (b₂ - a₂)

/-! ### 2. Prime-Power and General Homogeneous Weights on `ZMod q` -/

/-- The homogeneous weight on `ZMod (p ^ k)` for prime `p` and `k ≥ 1` (`main.tex`, Section 2.2,
following Heng–Yue): `0` at `0`, `p ^ (k - 1)` on `p ^ (k - 1) ZMod (p ^ k) \ {0}`, and
`(p - 1) * p ^ (k - 2)` elsewhere. -/
def primePowerHomogeneousWeight (p k : ℕ) (x : ZMod (p ^ k)) : ℕ :=
  if x = 0 then 0
  else if p ^ (k - 1) ∣ x.val then p ^ (k - 1)
  else (p - 1) * p ^ (k - 2)

/-- Zero has prime-power homogeneous weight `0`. -/
@[simp]
theorem primePowerHomogeneousWeight_zero (p k : ℕ) :
    primePowerHomogeneousWeight p k 0 = 0 := by
  simp [primePowerHomogeneousWeight]

/-- For `p > 0`, `p ^ (k - 1) ∣ x.val` characterizes the principal ideal
`p^(k-1) • ZMod (p^k)`. -/
theorem dvd_val_iff_exists_mul_pow {p k : ℕ} (hp : 0 < p) (x : ZMod (p ^ k)) :
    p ^ (k - 1) ∣ x.val ↔ ∃ y : ZMod (p ^ k), x = ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * y := by
  have hpk : 0 < p ^ k := pow_pos hp k
  have : NeZero (p ^ k) := ⟨hpk.ne'⟩
  have hdvd_pk : p ^ (k - 1) ∣ p ^ k := Nat.pow_dvd_pow p (Nat.sub_le k 1)
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(t : ZMod (p ^ k)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul]
  · rintro ⟨y, rfl⟩
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hdvd_pk).mpr (dvd_mul_right _ _)

/-- Axiomatic characterization of a homogeneous weight `w : ZMod q → ℝ` of average weight `lam`
(Constantinescu–Heise 1997; Honold 2001): `w 0 = 0`, `w` depends only on the generated principal
ideal `ZMod q · x`, and the average of `w` over every nonzero principal ideal equals `lam`. -/
structure IsHomogeneousWeight (q : ℕ) [NeZero q] (lam : ℝ) (w : ZMod q → ℝ) : Prop where
  /-- Zero has weight zero. -/
  map_zero : w 0 = 0
  /-- Elements generating the same principal ideal have equal weight. -/
  eq_of_ideal_eq : ∀ x y : ZMod q,
    Finset.image (· * x) Finset.univ = Finset.image (· * y) Finset.univ → w x = w y
  /-- The average of `w` over every nonzero principal ideal equals `lam`. -/
  sum_ideal_eq : ∀ x : ZMod q, x ≠ 0 →
    ∑ y ∈ Finset.image (· * x) Finset.univ, w y =
      lam * ((Finset.image (· * x) Finset.univ).card : ℝ)

/-- The canonical homogeneous weight on `ZMod q` with average weight `lam`:
`lam * (1 - μ(q / gcd(q, x.val)) / φ(q / gcd(q, x.val)))` (defined as `0` when `q = 0`). -/
noncomputable def homogeneousWeight (q : ℕ) (lam : ℝ) (x : ZMod q) : ℝ :=
  if q = 0 then 0
  else
    let m : ℕ := q / Nat.gcd q x.val
    lam * (1 - (ArithmeticFunction.moebius m : ℝ) / (Nat.totient m : ℝ))

/-- Evaluation of `homogeneousWeight` when `q ≠ 0`. -/
theorem homogeneousWeight_eq_of_ne_zero {q : ℕ} (hq : q ≠ 0) (lam : ℝ) (x : ZMod q) :
    homogeneousWeight q lam x =
      lam * (1 - (ArithmeticFunction.moebius (q / Nat.gcd q x.val) : ℝ) /
        (Nat.totient (q / Nat.gcd q x.val) : ℝ)) := by
  simp [homogeneousWeight, hq]

/-- Zero always has homogeneous weight `0`. -/
@[simp]
theorem homogeneousWeight_zero (q : ℕ) (lam : ℝ) : homogeneousWeight q lam 0 = 0 := by
  by_cases hq : q = 0
  · simp [homogeneousWeight, hq]
  · simp [homogeneousWeight, hq, Nat.div_self (Nat.pos_of_ne_zero hq)]

/-- Scaling law for `homogeneousWeight` in the average-weight parameter `lam`. -/
theorem homogeneousWeight_mul_lam (q : ℕ) (c lam : ℝ) (x : ZMod q) :
    homogeneousWeight q (c * lam) x = c * homogeneousWeight q lam x := by
  by_cases hq : q = 0
  · simp [homogeneousWeight, hq]
  · simp [homogeneousWeight, hq, mul_assoc]

private lemma gcd_val_neg {q : ℕ} [NeZero q] (x : ZMod q) :
    Nat.gcd q (-x).val = Nat.gcd q x.val := by
  have hsum : q ∣ x.val + (-x).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have h1 : Nat.gcd q (-x).val ∣ x.val + (-x).val := dvd_trans (Nat.gcd_dvd_left _ _) hsum
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp h1
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have h1 : Nat.gcd q x.val ∣ x.val + (-x).val := dvd_trans (Nat.gcd_dvd_left _ _) hsum
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp h1

/-- Negation preserves the homogeneous weight on `ZMod q`. -/
theorem homogeneousWeight_neg {q : ℕ} [NeZero q] (lam : ℝ) (x : ZMod q) :
    homogeneousWeight q lam (-x) = homogeneousWeight q lam x := by
  rw [homogeneousWeight_eq_of_ne_zero (NeZero.ne q),
    homogeneousWeight_eq_of_ne_zero (NeZero.ne q), gcd_val_neg]

/-- The homogeneous weight is nonnegative whenever `0 ≤ lam`. -/
theorem homogeneousWeight_nonneg {q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (x : ZMod q) :
    0 ≤ homogeneousWeight q lam x := by
  by_cases hq : q = 0
  · simp [homogeneousWeight, hq]
  · rw [homogeneousWeight_eq_of_ne_zero hq]
    set m : ℕ := q / Nat.gcd q x.val
    have hm_pos : 0 < m :=
      Nat.div_pos (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hq))
        (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq))
    have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hm_pos
    have hphi_ge_one : (1 : ℝ) ≤ (Nat.totient m : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hm_pos
    have hmu_le : (ArithmeticFunction.moebius m : ℝ) ≤ 1 := by
      have h2 : ArithmeticFunction.moebius m ≤ 1 :=
        (abs_le.mp ArithmeticFunction.abs_moebius_le_one).2
      exact_mod_cast h2
    have hdiv_le : (ArithmeticFunction.moebius m : ℝ) / (Nat.totient m : ℝ) ≤ 1 := by
      rw [div_le_one hphi_pos]
      exact hmu_le.trans hphi_ge_one
    exact mul_nonneg hlam (sub_nonneg.mpr hdiv_le)

/-- For `q > 1` and `lam > 0`, `homogeneousWeight q lam x = 0` iff `x = 0`. -/
theorem homogeneousWeight_eq_zero_iff {q : ℕ} (hq : 1 < q) {lam : ℝ} (hlam : 0 < lam)
    (x : ZMod q) : homogeneousWeight q lam x = 0 ↔ x = 0 := by
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  constructor
  · intro h
    rw [homogeneousWeight_eq_of_ne_zero hq0, mul_eq_zero] at h
    rcases h with hlam0 | hsub
    · linarith
    · set m : ℕ := q / Nat.gcd q x.val
      have hm_pos : 0 < m :=
        Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))
      have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hm_pos
      have hdiv : (ArithmeticFunction.moebius m : ℝ) / (Nat.totient m : ℝ) = 1 := by linarith
      have hmu_eq : (ArithmeticFunction.moebius m : ℝ) = (Nat.totient m : ℝ) := by
        rwa [div_eq_one_iff_eq hphi_pos.ne'] at hdiv
      have hmu_int : ArithmeticFunction.moebius m = (Nat.totient m : ℤ) := by
        exact_mod_cast hmu_eq
      have hphi_le : (Nat.totient m : ℤ) ≤ 1 := by
        rw [← hmu_int]
        exact (abs_le.mp ArithmeticFunction.abs_moebius_le_one).2
      have hphi_eq_one : Nat.totient m = 1 := by
        have hp1 : 1 ≤ Nat.totient m := Nat.totient_pos.mpr hm_pos
        omega
      have hm_le2 : m ≤ 2 := by
        by_contra hm3
        push Not at hm3
        have h2 : 2 ≤ Nat.totient m := by
          have := Nat.totient_even (by omega : 2 < m)
          have hpos : 0 < Nat.totient m := Nat.totient_pos.mpr hm_pos
          rcases this with ⟨t, ht⟩
          omega
        omega
      have hm1 : m = 1 := by
        rcases show m = 1 ∨ m = 2 by omega with hm1 | hm2
        · exact hm1
        · rw [hm2, ArithmeticFunction.moebius_apply_prime Nat.prime_two] at hmu_int
          omega
      have hgcd : Nat.gcd q x.val = q := by
        have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left q x.val)
        change m * Nat.gcd q x.val = q at hmul
        rw [hm1, one_mul] at hmul
        exact hmul
      have hq_dvd : q ∣ x.val := by
        have h1 := Nat.gcd_dvd_right q x.val
        rwa [hgcd] at h1
      have hxval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd (ZMod.val_lt x)
      exact (ZMod.val_eq_zero x).mp hxval
  · rintro rfl
    exact homogeneousWeight_zero q lam

/-- For a prime `p` and `x : ZMod p`, the `φ(p)`-scaled homogeneous weight is `0` at `0` and `p`
at every nonzero element. -/
theorem homogeneousWeight_prime_phi {p : ℕ} (hp : p.Prime) (x : ZMod p) :
    homogeneousWeight p (Nat.totient p : ℝ) x = if x = 0 then 0 else (p : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right (fun h ↦ absurd h hx), homogeneousWeight_eq_of_ne_zero hp.ne_zero]
    have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
    have hxval_lt : x.val < p := ZMod.val_lt x
    have hcop : Nat.gcd p x.val = 1 := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p x.val) with h1 | hp'
      · exact h1
      · have hd : p ∣ x.val := by
          have h := Nat.gcd_dvd_right p x.val
          rwa [hp'] at h
        have := Nat.le_of_dvd hxval_pos hd
        omega
    rw [hcop, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    rw [hp1]
    push_cast
    field_simp
    ring

/-- For a prime `p`, `k ≥ 2`, and `λ = p ^ (k - 1) - p ^ (k - 2)` (`main.tex`, Section 2.2 and
Remark), `homogeneousWeight` agrees identically with the piecewise Heng–Yue homogeneous weight
`primePowerHomogeneousWeight`. -/
theorem homogeneousWeight_primePow_eq {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (x : ZMod (p ^ k)) :
    homogeneousWeight (p ^ k) ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) x =
      (primePowerHomogeneousWeight p k x : ℝ) := by
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have : NeZero (p ^ k) := ⟨hpk0⟩
  by_cases hx : x = 0
  · subst hx; simp
  · rw [homogeneousWeight_eq_of_ne_zero hpk0, primePowerHomogeneousWeight,
      ite_eq_right (fun h ↦ absurd h hx)]
    have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
    have hxval_lt : x.val < p ^ k := ZMod.val_lt x
    obtain ⟨j, hj_le, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) x.val)
    have hj_lt : j < k := by
      by_contra hge
      have hjk : j = k := by omega
      rw [hjk] at hgcd
      have hdvd : p ^ k ∣ x.val := by
        have h := Nat.gcd_dvd_right (p ^ k) x.val
        rwa [hgcd] at h
      have := Nat.le_of_dvd hxval_pos hdvd
      omega
    have hm_eq : p ^ k / Nat.gcd (p ^ k) x.val = p ^ (k - j) := by
      rw [hgcd, Nat.pow_div hj_le hp.pos]
    rw [hm_eq]
    by_cases hdiv : p ^ (k - 1) ∣ x.val
    · simp only [hdiv, ↓reduceIte]
      have hj_eq : j = k - 1 := by
        have h1 : p ^ (k - 1) ∣ p ^ j := by
          rw [← hgcd]
          exact Nat.dvd_gcd (Nat.pow_dvd_pow p (Nat.sub_le k 1)) hdiv
        have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
        omega
      have hkj : k - j = 1 := by omega
      rw [hkj, pow_one, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      have hpow : (p : ℝ) ^ (k - 1) = (p : ℝ) ^ (k - 2) * (p : ℝ) := by
        rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      rw [hp1]
      push_cast
      rw [hpow]
      field_simp
      ring
    · rw [ite_eq_right (fun h ↦ absurd h hdiv)]
      have hj_le2 : j ≤ k - 2 := by
        by_contra hgt
        have hj_eq : j = k - 1 := by omega
        have h1 := Nat.gcd_dvd_right (p ^ k) x.val
        rw [hgcd, hj_eq] at h1
        exact hdiv h1
      have hkj_ne1 : k - j ≠ 1 := by omega
      have hkj_ne0 : k - j ≠ 0 := by omega
      rw [ArithmeticFunction.moebius_apply_prime_pow hp hkj_ne0,
        ite_eq_right (fun h ↦ absurd h hkj_ne1)]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      have hpow : (p : ℝ) ^ (k - 1) = (p : ℝ) ^ (k - 2) * (p : ℝ) := by
        rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      simp only [Int.cast_zero, zero_div, sub_zero, Nat.cast_mul, Nat.cast_pow, hp1, hpow]
      ring

/-- For a prime `p` and `k = 1`, `homogeneousWeight` with `λ = (p - 1) / p` agrees with
`primePowerHomogeneousWeight p 1` (the Hamming weight). -/
theorem homogeneousWeight_primePow_one_eq {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 1)) :
    homogeneousWeight (p ^ 1) (((p : ℝ) - 1) / p) x =
      (primePowerHomogeneousWeight p 1 x : ℝ) := by
  have hp0 : p ^ 1 ≠ 0 := pow_ne_zero 1 hp.ne_zero
  have : NeZero (p ^ 1) := ⟨hp0⟩
  by_cases hx : x = 0
  · subst hx; simp
  · rw [homogeneousWeight_eq_of_ne_zero hp0, primePowerHomogeneousWeight,
      ite_eq_right (fun h ↦ absurd h hx)]
    simp only [Nat.sub_self, pow_zero, one_dvd, ↓reduceIte, Nat.cast_one]
    have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
    have hxval_lt : x.val < p := by simpa using ZMod.val_lt x
    have hcop : Nat.gcd (p ^ 1) x.val = 1 := by
      have h1 : Nat.gcd (p ^ 1) x.val = Nat.gcd p x.val := by simp [pow_one]
      rw [h1]
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p x.val) with h | hp'
      · exact h
      · have hd : p ∣ x.val := by
          have hd' := Nat.gcd_dvd_right p x.val
          rwa [hp'] at hd'
        have := Nat.le_of_dvd hxval_pos hd
        omega
    rw [hcop, Nat.div_one, pow_one, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    rw [hp1]
    push_cast
    field_simp
    ring

/-! ### 3. Existence and Uniqueness of the Homogeneous Weight on `ZMod q` -/

private lemma mem_ideal_image_iff_dvd {q : ℕ} [NeZero q] (x y : ZMod q) :
    y ∈ Finset.image (· * x) Finset.univ ↔ Nat.gcd q x.val ∣ y.val := by
  have hd_dvd_q : Nat.gcd q x.val ∣ q := Nat.gcd_dvd_left q x.val
  constructor
  · intro hy
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
    rw [ZMod.val_mul]
    exact (Nat.dvd_mod_iff hd_dvd_q).mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_right q x.val) _)
  · rintro ⟨t, ht⟩
    have hbez : (Nat.gcd q x.val : ℤ) =
        (q : ℤ) * Nat.gcdA q x.val + (x.val : ℤ) * Nat.gcdB q x.val :=
      Nat.gcd_eq_gcd_ab q x.val
    let r : ZMod q := (t : ZMod q) * (Nat.gcdB q x.val : ZMod q)
    refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩
    have hcast : ((Nat.gcd q x.val : ℕ) : ZMod q) = (Nat.gcdB q x.val : ZMod q) * x := by
      have h := congrArg (Int.cast (R := ZMod q)) hbez
      push_cast at h
      simpa [ZMod.natCast_self, ZMod.natCast_zmod_val, mul_comm] using h
    calc r * x = (t : ZMod q) * ((Nat.gcdB q x.val : ZMod q) * x) := by dsimp [r]; ring
      _ = (t : ZMod q) * ((Nat.gcd q x.val : ℕ) : ZMod q) := by rw [hcast]
      _ = ((Nat.gcd q x.val * t : ℕ) : ZMod q) := by push_cast; ring
      _ = (y.val : ZMod q) := by rw [ht]
      _ = y := ZMod.natCast_zmod_val y

private lemma ideal_image_eq_iff_gcd_eq {q : ℕ} [NeZero q] (x y : ZMod q) :
    Finset.image (· * x) Finset.univ = Finset.image (· * y) Finset.univ ↔
      Nat.gcd q x.val = Nat.gcd q y.val := by
  constructor
  · intro h
    have hx_mem : x ∈ Finset.image (· * y) Finset.univ := by
      rw [← h]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_mul x⟩
    have hy_mem : y ∈ Finset.image (· * x) Finset.univ := by
      rw [h]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_mul y⟩
    have h1 := (mem_ideal_image_iff_dvd y x).mp hx_mem
    have h2 := (mem_ideal_image_iff_dvd x y).mp hy_mem
    exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h2)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h1)
  · intro h
    ext z
    rw [mem_ideal_image_iff_dvd, mem_ideal_image_iff_dvd, h]

private lemma card_ideal_image_eq {q : ℕ} [NeZero q] (x : ZMod q) :
    (Finset.image (· * x) Finset.univ).card = q / Nat.gcd q x.val := by
  set d := Nat.gcd q x.val
  set m := q / d
  have hq : 0 < q := NeZero.pos q
  have hd_dvd : d ∣ q := Nat.gcd_dvd_left q x.val
  have hdm : d * m = q := Nat.mul_div_cancel' hd_dvd
  have heq : Finset.image (· * x) Finset.univ =
      Finset.image (fun t : Fin m ↦ ((d * t.val : ℕ) : ZMod q)) Finset.univ := by
    ext y
    rw [mem_ideal_image_iff_dvd, Finset.mem_image]
    constructor
    · rintro ⟨t, ht⟩
      have ht_lt : t < m := by
        have hlt : d * t < d * m := by rw [← ht, hdm]; exact ZMod.val_lt y
        exact Nat.lt_of_mul_lt_mul_left hlt
      exact ⟨⟨t, ht_lt⟩, Finset.mem_univ _, by rw [← ht, ZMod.natCast_zmod_val]⟩
    · rintro ⟨t, -, rfl⟩
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff hd_dvd).mpr (dvd_mul_right d t.val)
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ ht
    have hv := congrArg ZMod.val ht
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hq
    have h1 : d * t₁.val < q := by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left t₁.isLt hd_pos
    have h2 : d * t₂.val < q := by rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left t₂.isLt hd_pos
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd_pos hv)

private lemma card_filter_ideal_gcd_eq {q d r : ℕ} [NeZero q] (hd : d ∣ q) (hr : r ∣ q / d) :
    ((Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ).filter
      fun y : ZMod q ↦ q / Nat.gcd q y.val = r).card = Nat.totient r := by
  have hq : 0 < q := NeZero.pos q
  set m := q / d
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hdm : d * m = q := Nat.mul_div_cancel' hd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hd) hd_pos
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr hm_pos
  set g := m / r
  have hgr : g * r = m := Nat.div_mul_cancel hr
  have hg_pos : 0 < g := Nat.pos_of_mul_pos_right (hgr.symm ▸ hm_pos)
  have hdg_pos : 0 < d * g := Nat.mul_pos hd_pos hg_pos
  have hdgr : d * g * r = q := by rw [mul_assoc, hgr, hdm]
  have hdvd_val_d : Nat.gcd q ((d : ℕ) : ZMod q).val = d := by
    rw [ZMod.val_natCast]
    by_cases hlt : d < q
    · rw [Nat.mod_eq_of_lt hlt, Nat.gcd_eq_right hd]
    · have hdq : d = q := le_antisymm (Nat.le_of_dvd hq hd) (Nat.le_of_not_lt hlt)
      subst hdq; simp
  have heq : (Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ).filter
      (fun y : ZMod q ↦ q / Nat.gcd q y.val = r) =
      ((Finset.range r).filter fun s ↦ r.Coprime s).image
        (fun s ↦ ((d * g * s : ℕ) : ZMod q)) := by
    ext y
    rw [Finset.mem_filter, mem_ideal_image_iff_dvd, hdvd_val_d, Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht⟩, hqr⟩
      have hgcd_y : Nat.gcd q y.val = d * g := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left q y.val)
        rw [hqr] at h1
        have h2 : r * (d * g) = q := by linarith
        exact Nat.eq_of_mul_eq_mul_left hr_pos (h1.trans h2.symm)
      have hdg_dvd : d * g ∣ d * t := by rw [← ht, ← hgcd_y]; exact Nat.gcd_dvd_right q y.val
      have hg_dvd : g ∣ t := (mul_dvd_mul_iff_left hd_pos.ne').mp hdg_dvd
      obtain ⟨s, rfl⟩ := hg_dvd
      have hs_lt : s < r := by
        have hlt : d * g * s < d * g * r := by rw [hdgr, mul_assoc, ← ht]; exact ZMod.val_lt y
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hcop : r.Coprime s := by
        have hgcd2 : Nat.gcd (d * g * r) (d * g * s) = d * g := by
          rw [hdgr, mul_assoc, ← ht, hgcd_y]
        rw [Nat.gcd_mul_left] at hgcd2
        exact Nat.eq_of_mul_eq_mul_left hdg_pos (by simpa using hgcd2)
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, hcop⟩, ?_⟩
      rw [mul_assoc, ← ht, ZMod.natCast_zmod_val]
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs_lt, hcop⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_range] at hs_lt
      have hlt : d * g * s < q := by rw [← hdgr]; exact Nat.mul_lt_mul_of_pos_left hs_lt hdg_pos
      have hval : ((d * g * s : ℕ) : ZMod q).val = d * g * s := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine ⟨?_, ?_⟩
      · rw [hval, mul_assoc]; exact dvd_mul_right d (g * s)
      · rw [hval, ← hdgr, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one,
          Nat.mul_div_cancel_left r hdg_pos]
  rw [heq, Finset.card_image_of_injOn]
  · rw [Nat.totient_eq_card_coprime]
  · intro s₁ hs₁ s₂ hs₂ h
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hdgr]; exact Nat.mul_lt_mul_of_pos_left h1 hdg_pos),
      Nat.mod_eq_of_lt (by rw [← hdgr]; exact Nat.mul_lt_mul_of_pos_left h2 hdg_pos)] at hv
    exact Nat.eq_of_mul_eq_mul_left hdg_pos hv

/-- The canonical function `homogeneousWeight q lam` satisfies the Constantinescu–Heise / Honold
axioms `IsHomogeneousWeight q lam` on `ZMod q` (`q > 0`). -/
theorem isHomogeneousWeight_homogeneousWeight {q : ℕ} [NeZero q] (lam : ℝ) :
    IsHomogeneousWeight q lam (homogeneousWeight q lam) := by
  have hq : 0 < q := NeZero.pos q
  refine ⟨homogeneousWeight_zero q lam, fun x y hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hgcd := (ideal_image_eq_iff_gcd_eq x y).mp hxy
    rw [homogeneousWeight_eq_of_ne_zero (NeZero.ne q),
      homogeneousWeight_eq_of_ne_zero (NeZero.ne q), hgcd]
  · set d := Nat.gcd q x.val
    set m := q / d
    have hd : d ∣ q := Nat.gcd_dvd_left q x.val
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
    have hdm : d * m = q := Nat.mul_div_cancel' hd
    have hm_gt1 : 1 < m := by
      have hd_lt : d < q := by
        by_contra hge
        have hdq : d = q := le_antisymm (Nat.le_of_dvd hq hd) (Nat.le_of_not_lt hge)
        have hq_dvd : q ∣ x.val := by
          have h := Nat.gcd_dvd_right q x.val
          change d ∣ x.val at h
          rwa [hdq] at h
        exact hx ((ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hq_dvd (ZMod.val_lt x)))
      have hm_ne0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hd) hd_pos).ne'
      rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm_ne0) with h1 | hgt
      · exfalso; rw [← h1, mul_one] at hdm; omega
      · exact hgt
    have hideal_eq : Finset.image (· * x) Finset.univ =
        Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ := by
      rw [ideal_image_eq_iff_gcd_eq]
      have hd_lt : d < q := by nlinarith
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, Nat.gcd_eq_right hd]
    rw [hideal_eq]
    have hcard : (Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ).card = m := by
      rw [← hideal_eq, card_ideal_image_eq]
    rw [hcard]
    have hmaps : ∀ y ∈ Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ,
        q / Nat.gcd q y.val ∈ m.divisors := fun y hy ↦ by
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      have hd_dvd_y : d ∣ y.val := (mem_ideal_image_iff_dvd x y).mp (hideal_eq ▸ hy)
      have hd_dvd_g : d ∣ Nat.gcd q y.val := Nat.dvd_gcd hd hd_dvd_y
      obtain ⟨k, hk⟩ := hd_dvd_g
      have hg_dvd : d * k ∣ d * m := by rw [← hk, hdm]; exact Nat.gcd_dvd_left q y.val
      have hk_dvd_m : k ∣ m := (mul_dvd_mul_iff_left hd_pos.ne').mp hg_dvd
      have hdiv_eq : q / Nat.gcd q y.val = m / k := by
        rw [hk, ← hdm, Nat.mul_div_mul_left m k hd_pos]
      rw [hdiv_eq]
      exact Nat.div_dvd_of_dvd hk_dvd_m
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ r ∈ m.divisors,
        ∑ y ∈ (Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ).filter
          (fun y : ZMod q ↦ q / Nat.gcd q y.val = r), homogeneousWeight q lam y =
          lam * ((Nat.totient r : ℝ) - (ArithmeticFunction.moebius r : ℝ)) := fun r hr ↦ by
      have hr_dvd : r ∣ m := (Nat.mem_divisors.mp hr).1
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
      have hphi_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
      have hcongr : ∀ y ∈ (Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ).filter
          (fun y : ZMod q ↦ q / Nat.gcd q y.val = r),
          homogeneousWeight q lam y =
            lam * (1 - (ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ)) := fun y hy ↦ by
        rw [homogeneousWeight_eq_of_ne_zero (NeZero.ne q), (Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        card_filter_ideal_gcd_eq hd hr_dvd, nsmul_eq_mul]
      field_simp
    rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hsum_phi : ∑ r ∈ m.divisors, (Nat.totient r : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sum_totient m
    have hsum_mu : ∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℝ) = 0 := by
      have hmu_int : ∑ r ∈ m.divisors, ArithmeticFunction.moebius r = 0 := by
        have h1 := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
          ite_eq_right (by omega : m ≠ 1)] at h1
        exact h1
      exact_mod_cast hmu_int
    rw [hsum_phi, hsum_mu, sub_zero]

/-- **Uniqueness of the homogeneous weight on `ZMod q`** (`main.tex`, Abstract and Section 1):
any function satisfying `IsHomogeneousWeight q lam` coincides with `homogeneousWeight q lam`. -/
theorem IsHomogeneousWeight.eq_homogeneousWeight {q : ℕ} [NeZero q] {lam : ℝ}
    {w : ZMod q → ℝ} (hw : IsHomogeneousWeight q lam w) :
    w = homogeneousWeight q lam := by
  have hq : 0 < q := NeZero.pos q
  have hcanon := isHomogeneousWeight_homogeneousWeight (q := q) lam
  have hdiv_eq : ∀ m : ℕ, m ∣ q → ∀ x : ZMod q, q / Nat.gcd q x.val = m →
      w x = homogeneousWeight q lam x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm x hxm
      rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.pos_of_dvd_of_pos hm hq).ne') with
        rfl | hm_gt1
      · have hgcd : Nat.gcd q x.val = q := by
          have := Nat.div_mul_cancel (Nat.gcd_dvd_left q x.val)
          rw [hxm, one_mul] at this
          exact this
        have hq_dvd : q ∣ x.val := by
          have h := Nat.gcd_dvd_right q x.val
          rwa [hgcd] at h
        have hx0 : x = 0 :=
          (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hq_dvd (ZMod.val_lt x))
        rw [hx0, hw.map_zero, hcanon.map_zero]
      · have hx_ne : x ≠ 0 := by
          rintro rfl
          simp [Nat.div_self hq] at hxm
          omega
        set d := Nat.gcd q x.val
        have hd : d ∣ q := Nat.gcd_dvd_left q x.val
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
        have hdm : d * m = q := by rw [← hxm]; exact Nat.mul_div_cancel' hd
        have hideal_eq : Finset.image (· * x) Finset.univ =
            Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ := by
          rw [ideal_image_eq_iff_gcd_eq]
          have hd_lt : d < q := by nlinarith
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, Nat.gcd_eq_right hd]
        have hsum_eq : ∑ y ∈ Finset.image (· * x) Finset.univ, w y =
            ∑ y ∈ Finset.image (· * x) Finset.univ, homogeneousWeight q lam y :=
          (hw.sum_ideal_eq x hx_ne).trans (hcanon.sum_ideal_eq x hx_ne).symm
        let S := Finset.image (· * x) Finset.univ
        let S_eq := S.filter fun y : ZMod q ↦ q / Nat.gcd q y.val = m
        let S_ne := S.filter fun y : ZMod q ↦ q / Nat.gcd q y.val ≠ m
        have hpart_w : ∑ y ∈ S, w y = ∑ y ∈ S_eq, w y + ∑ y ∈ S_ne, w y :=
          (Finset.sum_filter_add_sum_filter_not S
            (fun y : ZMod q ↦ q / Nat.gcd q y.val = m) w).symm
        have hpart_c : ∑ y ∈ S, homogeneousWeight q lam y =
            ∑ y ∈ S_eq, homogeneousWeight q lam y + ∑ y ∈ S_ne, homogeneousWeight q lam y :=
          (Finset.sum_filter_add_sum_filter_not S
            (fun y : ZMod q ↦ q / Nat.gcd q y.val = m) (homogeneousWeight q lam)).symm
        have hne_eq : ∑ y ∈ S_ne, w y = ∑ y ∈ S_ne, homogeneousWeight q lam y := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          obtain ⟨hyS, hy_ne⟩ := Finset.mem_filter.mp hy
          set r := q / Nat.gcd q y.val
          have hd_dvd_y : d ∣ y.val := (mem_ideal_image_iff_dvd x y).mp hyS
          have hd_dvd_g : d ∣ Nat.gcd q y.val := Nat.dvd_gcd hd hd_dvd_y
          have hr_dvd_m : r ∣ m := by
            obtain ⟨k, hk⟩ := hd_dvd_g
            have hk_dvd : k ∣ m := (mul_dvd_mul_iff_left hd_pos.ne').mp (by
              rw [← hk, hdm]; exact Nat.gcd_dvd_left q y.val)
            have : r = m / k := by
              change q / Nat.gcd q y.val = m / k
              rw [hk, ← hdm, Nat.mul_div_mul_left m k hd_pos]
            rw [this]
            exact Nat.div_dvd_of_dvd hk_dvd
          have hr_lt : r < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hr_dvd_m) hy_ne
          exact ih r hr_lt (dvd_trans hr_dvd_m hm) y rfl
        have heq_const_w : ∀ y ∈ S_eq, w y = w x := fun y hy ↦ by
          have hy_m : q / Nat.gcd q y.val = m := (Finset.mem_filter.mp hy).2
          have hgcd_eq : Nat.gcd q y.val = Nat.gcd q x.val := by
            have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left q y.val)
            have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left q x.val)
            rw [hy_m] at h1; rw [hxm] at h2
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (h1.trans h2.symm)
          exact hw.eq_of_ideal_eq y x ((ideal_image_eq_iff_gcd_eq y x).mpr hgcd_eq)
        have heq_const_c : ∀ y ∈ S_eq, homogeneousWeight q lam y = homogeneousWeight q lam x :=
          fun y hy ↦ by
            have hy_m : q / Nat.gcd q y.val = m := (Finset.mem_filter.mp hy).2
            rw [homogeneousWeight_eq_of_ne_zero (NeZero.ne q),
              homogeneousWeight_eq_of_ne_zero (NeZero.ne q), hy_m, hxm]
        have hS_eq_card : S_eq.card = Nat.totient m := by
          have : S_eq = (Finset.image (· * ((d : ℕ) : ZMod q)) Finset.univ).filter
              (fun y : ZMod q ↦ q / Nat.gcd q y.val = m) := by
            simp only [S_eq, S, hideal_eq]
          rw [this]
          have hqd : q / d = m := hxm
          exact card_filter_ideal_gcd_eq hd (hqd ▸ dvd_rfl)
        have hEqSum : ∑ y ∈ S_eq, w y = ∑ y ∈ S_eq, homogeneousWeight q lam y := by linarith
        rw [Finset.sum_congr rfl heq_const_w, Finset.sum_congr rfl heq_const_c,
          Finset.sum_const, Finset.sum_const, hS_eq_card, nsmul_eq_mul, nsmul_eq_mul] at hEqSum
        have hphi_ne : (Nat.totient m : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < m)).ne'
        exact mul_left_cancel₀ hphi_ne hEqSum
  funext x
  exact hdiv_eq (q / Nat.gcd q x.val) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q x.val)) x rfl

/-! ### 4. Vector Homogeneous Weight, Distance, and Covering Radius -/

/-- The homogeneous weight of a vector `x : ι → ZMod q` (`main.tex`, Section 2.2). -/
noncomputable def vecHomogeneousWeight {ι : Type*} [Fintype ι]
    (q : ℕ) (lam : ℝ) (x : ι → ZMod q) : ℝ :=
  ∑ i : ι, homogeneousWeight q lam (x i)

/-- Coordinate sum formula for `vecHomogeneousWeight`. -/
theorem vecHomogeneousWeight_eq_sum {ι : Type*} [Fintype ι]
    (q : ℕ) (lam : ℝ) (x : ι → ZMod q) :
    vecHomogeneousWeight q lam x = ∑ i : ι, homogeneousWeight q lam (x i) := by
  rfl

/-- Zero vector has homogeneous weight `0`. -/
@[simp]
theorem vecHomogeneousWeight_zero {ι : Type*} [Fintype ι] (q : ℕ) (lam : ℝ) :
    vecHomogeneousWeight q lam (0 : ι → ZMod q) = 0 := by
  simp [vecHomogeneousWeight]

/-- Scaling law for `vecHomogeneousWeight`. -/
theorem vecHomogeneousWeight_mul_lam {ι : Type*} [Fintype ι]
    (q : ℕ) (c lam : ℝ) (x : ι → ZMod q) :
    vecHomogeneousWeight q (c * lam) x = c * vecHomogeneousWeight q lam x := by
  simp only [vecHomogeneousWeight, homogeneousWeight_mul_lam, Finset.mul_sum]

/-- Negation preserves `vecHomogeneousWeight`. -/
theorem vecHomogeneousWeight_neg {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] (lam : ℝ) (x : ι → ZMod q) :
    vecHomogeneousWeight q lam (-x) = vecHomogeneousWeight q lam x := by
  simp only [vecHomogeneousWeight, Pi.neg_apply, homogeneousWeight_neg]

/-- Nonnegativity of `vecHomogeneousWeight` when `0 ≤ lam`. -/
theorem vecHomogeneousWeight_nonneg {ι : Type*} [Fintype ι]
    {q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (x : ι → ZMod q) :
    0 ≤ vecHomogeneousWeight q lam x :=
  Finset.sum_nonneg fun i _ ↦ homogeneousWeight_nonneg hlam (x i)

/-- Reindexing coordinates preserves `vecHomogeneousWeight`. -/
theorem vecHomogeneousWeight_comp_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (q : ℕ) (lam : ℝ) (x : ι₂ → ZMod q) :
    vecHomogeneousWeight q lam (x ∘ e) = vecHomogeneousWeight q lam x :=
  Fintype.sum_equiv e (fun i ↦ homogeneousWeight q lam (x (e i)))
    (fun j ↦ homogeneousWeight q lam (x j)) (fun _ ↦ rfl)

/-- For a prime `p`, the `φ(p)`-scaled vector homogeneous weight is `p` times the Hamming weight. -/
theorem vecHomogeneousWeight_prime_phi_eq_mul_hammingNorm {ι : Type*} [Fintype ι]
    {p : ℕ} (hp : p.Prime) (x : ι → ZMod p) :
    vecHomogeneousWeight p (Nat.totient p : ℝ) x = (p : ℝ) * (hammingNorm x : ℝ) := by
  classical
  simp only [vecHomogeneousWeight, homogeneousWeight_prime_phi hp, hammingNorm, Finset.card_filter,
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = 0 <;> simp [h]

/-- The homogeneous distance `d(x, y) = wt(x - y)` on `ι → ZMod q` (`main.tex`, Section 2.2). -/
noncomputable def homogeneousDist {ι : Type*} [Fintype ι]
    (q : ℕ) (lam : ℝ) (x y : ι → ZMod q) : ℝ :=
  vecHomogeneousWeight q lam (x - y)

/-- Expressing `homogeneousDist` via `vecHomogeneousWeight` of the difference. -/
theorem homogeneousDist_eq_vecHomogeneousWeight {ι : Type*} [Fintype ι]
    (q : ℕ) (lam : ℝ) (x y : ι → ZMod q) :
    homogeneousDist q lam x y = vecHomogeneousWeight q lam (x - y) := by
  rfl

/-- Distance of a vector to itself is `0`. -/
@[simp]
theorem homogeneousDist_self {ι : Type*} [Fintype ι] (q : ℕ) (lam : ℝ) (x : ι → ZMod q) :
    homogeneousDist q lam x x = 0 := by
  simp [homogeneousDist]

/-- Symmetry of homogeneous distance. -/
theorem homogeneousDist_comm {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (lam : ℝ) (x y : ι → ZMod q) :
    homogeneousDist q lam x y = homogeneousDist q lam y x := by
  rw [homogeneousDist, homogeneousDist, ← neg_sub y x, vecHomogeneousWeight_neg]

/-- Nonnegativity of homogeneous distance when `0 ≤ lam`. -/
theorem homogeneousDist_nonneg {ι : Type*} [Fintype ι] {q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x y : ι → ZMod q) : 0 ≤ homogeneousDist q lam x y :=
  vecHomogeneousWeight_nonneg hlam (x - y)

/-- Scaling law for `homogeneousDist`. -/
theorem homogeneousDist_mul_lam {ι : Type*} [Fintype ι]
    (q : ℕ) (c lam : ℝ) (x y : ι → ZMod q) :
    homogeneousDist q (c * lam) x y = c * homogeneousDist q lam x y :=
  vecHomogeneousWeight_mul_lam q c lam (x - y)

/-- For a prime `p`, the `φ(p)`-scaled homogeneous distance is `p` times the Hamming distance. -/
theorem homogeneousDist_prime_phi_eq_mul_hammingDist {ι : Type*} [Fintype ι]
    {p : ℕ} (hp : p.Prime) (x y : ι → ZMod p) :
    homogeneousDist p (Nat.totient p : ℝ) x y = (p : ℝ) * (hammingDist x y : ℝ) := by
  rw [homogeneousDist, vecHomogeneousWeight_prime_phi_eq_mul_hammingNorm hp]
  congr 1
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

/-- The homogeneous distance from `x` to a code `C ⊆ ι → ZMod q`. -/
noncomputable def homogeneousDistToCode {ι : Type*} [Fintype ι]
    (q : ℕ) (lam : ℝ) (x : ι → ZMod q) (C : Set (ι → ZMod q)) : ℝ :=
  sInf (homogeneousDist q lam x '' C)

/-- The covering radius `r(C) = max_{x} min_{c ∈ C} d(x, c)` of a code `C ⊆ ι → ZMod q` with
respect to the homogeneous distance (`main.tex`, Definition 2; `0` if `C` is empty). -/
noncomputable def homogeneousCoveringRadius {ι : Type*} [Fintype ι]
    (q : ℕ) (lam : ℝ) (C : Set (ι → ZMod q)) : ℝ := by
  classical
  exact if C.Nonempty then
    sSup (Set.range fun x : ι → ZMod q ↦ homogeneousDistToCode q lam x C)
  else 0

section CoveringRadiusAPI

variable {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]

/-- For a nonempty code `C ⊆ ι → ZMod q`, `homogeneousDistToCode` is attained at some codeword. -/
theorem exists_mem_homogeneousDist_eq_homogeneousDistToCode
    (lam : ℝ) (x : ι → ZMod q) {C : Set (ι → ZMod q)} (hC : C.Nonempty) :
    ∃ c ∈ C, homogeneousDist q lam x c = homogeneousDistToCode q lam x C := by
  classical
  let Cf : Finset (ι → ZMod q) := (Set.toFinite C).toFinset
  have hCf_ne : Cf.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := hC
    exact ⟨c₀, (Set.Finite.mem_toFinset _).mpr hc₀⟩
  obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image Cf (homogeneousDist q lam x) hCf_ne
  have hcC : c ∈ C := (Set.Finite.mem_toFinset _).mp hc_mem
  refine ⟨c, hcC, le_antisymm ?_ ?_⟩
  · exact le_csInf (hC.image _) (by
      rintro _ ⟨d, hd, rfl⟩
      exact hc_min d ((Set.Finite.mem_toFinset _).mpr hd))
  · exact csInf_le ((Set.toFinite C).image _).bddBelow ⟨c, hcC, rfl⟩

/-- `homogeneousDistToCode q lam x C ≤ homogeneousDist q lam x c` for every `c ∈ C`. -/
theorem homogeneousDistToCode_le (lam : ℝ) (x : ι → ZMod q) {C : Set (ι → ZMod q)}
    {c : ι → ZMod q} (hc : c ∈ C) :
    homogeneousDistToCode q lam x C ≤ homogeneousDist q lam x c :=
  csInf_le ((Set.toFinite C).image _).bddBelow ⟨c, hc, rfl⟩

/-- Lower bound characterization of `homogeneousDistToCode`: `r ≤ d(x, C)` iff every `c ∈ C` has
`r ≤ d(x, c)`. -/
theorem le_homogeneousDistToCode_iff (lam : ℝ) (x : ι → ZMod q) {C : Set (ι → ZMod q)}
    (hC : C.Nonempty) {r : ℝ} :
    r ≤ homogeneousDistToCode q lam x C ↔ ∀ c ∈ C, r ≤ homogeneousDist q lam x c := by
  constructor
  · intro hr c hc
    exact hr.trans (homogeneousDistToCode_le lam x hc)
  · intro h
    exact le_csInf (hC.image _) (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)

/-- For a nonempty code `C`, `homogeneousDistToCode q lam x C ≤ homogeneousCoveringRadius q lam C`
for every word `x`. -/
theorem homogeneousDistToCode_le_homogeneousCoveringRadius (lam : ℝ)
    {C : Set (ι → ZMod q)} (hC : C.Nonempty) (x : ι → ZMod q) :
    homogeneousDistToCode q lam x C ≤ homogeneousCoveringRadius q lam C := by
  simp only [homogeneousCoveringRadius, hC, ↓reduceIte]
  exact le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩

/-- Every nonempty code `C ⊆ ι → ZMod q` admits a deep hole attaining its covering radius. -/
theorem exists_word_homogeneousDistToCode_eq_homogeneousCoveringRadius (lam : ℝ)
    {C : Set (ι → ZMod q)} (hC : C.Nonempty) :
    ∃ x : ι → ZMod q, homogeneousDistToCode q lam x C = homogeneousCoveringRadius q lam C := by
  classical
  have huniv : (Finset.univ : Finset (ι → ZMod q)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨x, -, hx_max⟩ :=
    Finset.exists_max_image Finset.univ (fun y : ι → ZMod q ↦ homogeneousDistToCode q lam y C) huniv
  refine ⟨x, le_antisymm (homogeneousDistToCode_le_homogeneousCoveringRadius lam hC x) ?_⟩
  simp only [homogeneousCoveringRadius, hC, ↓reduceIte]
  exact csSup_le ⟨homogeneousDistToCode q lam 0 C, 0, rfl⟩ (by
    rintro _ ⟨y, rfl⟩
    exact hx_max y (Finset.mem_univ y))

/-- Upper bound criterion for `homogeneousCoveringRadius`: `r(C) ≤ B` iff every word `x` has a
codeword within homogeneous distance `B`. -/
theorem homogeneousCoveringRadius_le_iff (lam : ℝ) {C : Set (ι → ZMod q)} (hC : C.Nonempty)
    {B : ℝ} :
    homogeneousCoveringRadius q lam C ≤ B ↔
      ∀ x : ι → ZMod q, ∃ c ∈ C, homogeneousDist q lam x c ≤ B := by
  constructor
  · intro hle x
    obtain ⟨c, hc, hdist⟩ := exists_mem_homogeneousDist_eq_homogeneousDistToCode lam x hC
    exact ⟨c, hc,
      hdist.trans_le ((homogeneousDistToCode_le_homogeneousCoveringRadius lam hC x).trans hle)⟩
  · intro hall
    simp only [homogeneousCoveringRadius, hC, ↓reduceIte]
    refine csSup_le ⟨homogeneousDistToCode q lam 0 C, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc, hdist⟩ := hall x
    exact (homogeneousDistToCode_le lam x hc).trans hdist

/-- Lower bound criterion for `homogeneousCoveringRadius`: if some word `x` is at distance at least
`B` from every codeword in `C`, then `B ≤ r(C)`. -/
theorem le_homogeneousCoveringRadius_of_forall_le (lam : ℝ) {C : Set (ι → ZMod q)}
    (hC : C.Nonempty) (x : ι → ZMod q) {B : ℝ}
    (hx : ∀ c ∈ C, B ≤ homogeneousDist q lam x c) :
    B ≤ homogeneousCoveringRadius q lam C :=
  ((le_homogeneousDistToCode_iff lam x hC).mpr hx).trans
    (homogeneousDistToCode_le_homogeneousCoveringRadius lam hC x)

/-- Nonnegative scaling law for `homogeneousDistToCode`. -/
theorem homogeneousDistToCode_mul_lam {c : ℝ} (hc : 0 ≤ c) (lam : ℝ)
    (x : ι → ZMod q) {C : Set (ι → ZMod q)} (hC : C.Nonempty) :
    homogeneousDistToCode q (c * lam) x C = c * homogeneousDistToCode q lam x C := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_homogeneousDist_eq_homogeneousDistToCode lam x hC
  obtain ⟨v, hv, hv_eq⟩ := exists_mem_homogeneousDist_eq_homogeneousDistToCode (c * lam) x hC
  apply le_antisymm
  · calc homogeneousDistToCode q (c * lam) x C
        ≤ homogeneousDist q (c * lam) x u := homogeneousDistToCode_le (c * lam) x hu
      _ = c * homogeneousDist q lam x u := homogeneousDist_mul_lam q c lam x u
      _ = c * homogeneousDistToCode q lam x C := by rw [hu_eq]
  · calc c * homogeneousDistToCode q lam x C
        ≤ c * homogeneousDist q lam x v :=
          mul_le_mul_of_nonneg_left (homogeneousDistToCode_le lam x hv) hc
      _ = homogeneousDist q (c * lam) x v := (homogeneousDist_mul_lam q c lam x v).symm
      _ = homogeneousDistToCode q (c * lam) x C := hv_eq

/-- Nonnegative scaling law for `homogeneousCoveringRadius`. -/
theorem homogeneousCoveringRadius_mul_lam {c : ℝ} (hc : 0 ≤ c) (lam : ℝ)
    (C : Set (ι → ZMod q)) :
    homogeneousCoveringRadius q (c * lam) C = c * homogeneousCoveringRadius q lam C := by
  by_cases hC : C.Nonempty
  · obtain ⟨x, hx⟩ := exists_word_homogeneousDistToCode_eq_homogeneousCoveringRadius lam hC
    obtain ⟨y, hy⟩ := exists_word_homogeneousDistToCode_eq_homogeneousCoveringRadius (c * lam) hC
    apply le_antisymm
    · calc homogeneousCoveringRadius q (c * lam) C
          = homogeneousDistToCode q (c * lam) y C := hy.symm
        _ = c * homogeneousDistToCode q lam y C := homogeneousDistToCode_mul_lam hc lam y hC
        _ ≤ c * homogeneousCoveringRadius q lam C :=
            mul_le_mul_of_nonneg_left
              (homogeneousDistToCode_le_homogeneousCoveringRadius lam hC y) hc
    · calc c * homogeneousCoveringRadius q lam C
          = c * homogeneousDistToCode q lam x C := by rw [hx]
        _ = homogeneousDistToCode q (c * lam) x C :=
            (homogeneousDistToCode_mul_lam hc lam x hC).symm
        _ ≤ homogeneousCoveringRadius q (c * lam) C :=
            homogeneousDistToCode_le_homogeneousCoveringRadius (c * lam) hC x
  · simp [homogeneousCoveringRadius, hC]

/-- For a prime `p` and any code `C ⊆ ι → ZMod p`, the `φ(p)`-scaled homogeneous covering radius
equals `p` times the Hamming covering radius `TauCeti.coveringRadius C`. -/
theorem homogeneousCoveringRadius_prime_phi_eq_mul_coveringRadius
    {p : ℕ} [NeZero p] (hp : p.Prime) (C : Set (ι → ZMod p)) :
    homogeneousCoveringRadius p (Nat.totient p : ℝ) C =
      (p : ℝ) * (TauCeti.coveringRadius C : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  by_cases hC : C.Nonempty
  · apply le_antisymm
    · rw [homogeneousCoveringRadius_le_iff _ hC]
      intro x
      obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf x hC
      refine ⟨c, hc, ?_⟩
      rw [homogeneousDist_prime_phi_eq_mul_hammingDist hp, hdist]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (TauCeti.hammingDistInf_le_coveringRadius hC x)) hp_pos.le
    · have hle_all : ∀ y : ι → ZMod p,
          (TauCeti.hammingDistInf y C : ℝ) ≤
            homogeneousCoveringRadius p (Nat.totient p : ℝ) C / p := fun y ↦ by
        obtain ⟨c, hc, hdist⟩ := exists_mem_homogeneousDist_eq_homogeneousDistToCode
          (Nat.totient p : ℝ) y hC
        have h1 : (p : ℝ) * (TauCeti.hammingDistInf y C : ℝ) ≤
            homogeneousCoveringRadius p (Nat.totient p : ℝ) C := calc
          (p : ℝ) * (TauCeti.hammingDistInf y C : ℝ)
              ≤ (p : ℝ) * (hammingDist y c : ℝ) :=
                mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (TauCeti.hammingDistInf_le hc)) hp_pos.le
          _ = homogeneousDist p (Nat.totient p : ℝ) y c :=
                (homogeneousDist_prime_phi_eq_mul_hammingDist hp y c).symm
          _ = homogeneousDistToCode p (Nat.totient p : ℝ) y C := hdist
          _ ≤ homogeneousCoveringRadius p (Nat.totient p : ℝ) C :=
                homogeneousDistToCode_le_homogeneousCoveringRadius _ hC y
        exact (le_div_iff₀' hp_pos).mpr h1
      have hcov_le : (TauCeti.coveringRadius C : ℝ) ≤
          homogeneousCoveringRadius p (Nat.totient p : ℝ) C / p := by
        have hnat : TauCeti.coveringRadius C ≤
            Nat.floor (homogeneousCoveringRadius p (Nat.totient p : ℝ) C / p) := by
          rw [TauCeti.coveringRadius_le_iff hC]
          intro y
          obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hC
          refine ⟨c, hc, TauCeti.mem_hammingBall.mpr ?_⟩
          rw [hammingDist_comm, hdist]
          exact Nat.le_floor (hle_all y)
        have hnonneg : 0 ≤ homogeneousCoveringRadius p (Nat.totient p : ℝ) C / p :=
          le_trans (Nat.cast_nonneg _) (hle_all 0)
        exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnonneg)
      exact (le_div_iff₀' hp_pos).mp hcov_le
  · simp [homogeneousCoveringRadius, TauCeti.coveringRadius_def, hC]

/-- Coordinate reindexing preserves `homogeneousCoveringRadius` for `butsonCode`. -/
theorem homogeneousCoveringRadius_butsonCode_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ e₂ : ι₁ ≃ ι₂) (lam : ℝ) (H : Matrix ι₁ ι₁ ℂ) :
    homogeneousCoveringRadius q lam (butsonCode q (Matrix.reindex e₁ e₂ H)) =
      homogeneousCoveringRadius q lam (butsonCode q H) := by
  have hcode : butsonCode q (Matrix.reindex e₁ e₂ H) =
      (fun v : ι₁ → ZMod q ↦ v ∘ e₂.symm) '' butsonCode q H := by
    ext w
    simp only [mem_butsonCode, Set.mem_image]
    constructor
    · rintro ⟨i₂, α, rfl⟩
      refine ⟨Matrix.butsonLog q H (e₁.symm i₂) + Function.const ι₁ α,
        ⟨e₁.symm i₂, α, rfl⟩, ?_⟩
      ext j₂
      simp [Matrix.butsonLog_apply, Matrix.reindex_apply]
    · rintro ⟨_, ⟨i₁, α, rfl⟩, rfl⟩
      refine ⟨e₁ i₁, α, ?_⟩
      ext j₂
      simp [Matrix.butsonLog_apply, Matrix.reindex_apply]
  have hdist : ∀ x y : ι₁ → ZMod q,
      homogeneousDist q lam (x ∘ e₂.symm) (y ∘ e₂.symm) = homogeneousDist q lam x y := fun x y ↦
    vecHomogeneousWeight_comp_equiv e₂.symm q lam (x - y)
  by_cases hne : (butsonCode q H).Nonempty
  · have hne' : (butsonCode q (Matrix.reindex e₁ e₂ H)).Nonempty := by
      rw [hcode]; exact hne.image _
    apply le_antisymm
    · rw [homogeneousCoveringRadius_le_iff lam hne']
      intro x
      obtain ⟨c, hc, hle⟩ := (homogeneousCoveringRadius_le_iff lam hne).mp le_rfl (x ∘ e₂)
      refine ⟨c ∘ e₂.symm, hcode ▸ ⟨c, hc, rfl⟩, ?_⟩
      have hx : x = (x ∘ e₂) ∘ e₂.symm := by ext j; simp
      rw [hx, hdist]
      exact hle
    · rw [homogeneousCoveringRadius_le_iff lam hne]
      intro x
      obtain ⟨c', hc', hle⟩ := (homogeneousCoveringRadius_le_iff lam hne').mp le_rfl (x ∘ e₂.symm)
      rw [hcode] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      exact ⟨c, hc, (hdist x c).symm.trans_le hle⟩
  · have hne' : ¬ (butsonCode q (Matrix.reindex e₁ e₂ H)).Nonempty := by
      rw [hcode]; simpa using hne
    simp only [homogeneousCoveringRadius, hne, hne', ↓reduceIte]

end CoveringRadiusAPI

/-! ### 5. Strength and Translation Properties -/

/-- Translating a code by `v : ι → R` preserves orthogonal-array strength `s`. -/
theorem hasStrength_codeTranslate_iff {ι R : Type*} [AddGroup R] (s : ℕ) (v : ι → R)
    (C : Set (ι → R)) :
    HasStrength s (codeTranslate v C) ↔ HasStrength s C := by
  have hfiber (T : Finset ι) (u : T → R) :
      {x ∈ codeTranslate v C | ∀ i : T, x i = u i} =
        (fun c ↦ v + c) '' {c ∈ C | ∀ i : T, c i = -v i + u i} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_codeTranslate, Set.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hu⟩
      refine ⟨c, ⟨hc, fun i ↦ ?_⟩, rfl⟩
      have hi : v i + c i = u i := hu i
      rw [← hi, neg_add_cancel_left]
    · rintro ⟨c, ⟨hc, hc_eq⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, fun i ↦ by rw [Pi.add_apply, hc_eq i, add_neg_cancel_left]⟩
  constructor <;> rintro ⟨μ, hμ⟩ <;> refine ⟨μ, fun T hT u ↦ ?_⟩
  · have h := hμ hT (fun i : T ↦ v i + u i)
    rw [hfiber] at h
    simp only [neg_add_cancel_left] at h
    exact ⟨Set.Finite.of_finite_image h.1 (add_right_injective v).injOn,
      (Set.ncard_image_of_injective _ (add_right_injective v)).symm.trans h.2⟩
  · rw [hfiber]
    have h := hμ hT (fun i : T ↦ -v i + u i)
    exact ⟨h.1.image _, (Set.ncard_image_of_injective _ (add_right_injective v)).trans h.2⟩

/-- Every self-complementary code over a finite additive commutative group has strength `1`. -/
theorem hasStrength_one_of_isSelfComplementaryCode {ι R : Type*} [Finite ι] [AddCommGroup R]
    [Finite R] {C : Set (ι → R)} (hSC : IsSelfComplementaryCode C) :
    HasStrength 1 C := by
  classical
  let : Fintype R := Fintype.ofFinite R
  refine ⟨C.ncard / Fintype.card R, fun T hT u ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hT
  have hset : {x ∈ C | ∀ j : ({i} : Finset ι), x j = u j} =
      {x ∈ C | x i = u ⟨i, Finset.mem_singleton_self i⟩} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦
      ⟨fun h ↦ h ⟨i, Finset.mem_singleton_self i⟩, fun h ⟨j, hj⟩ ↦ ?_⟩
    obtain rfl : j = i := Finset.mem_singleton.mp hj
    exact h
  rw [hset]
  refine ⟨Set.toFinite _, ?_⟩
  have hm := ncard_filter_coord_eq_of_isSelfComplementary hSC i
    (u ⟨i, Finset.mem_singleton_self i⟩)
  have hpos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨0⟩
  have hdvd : Fintype.card R ∣ C.ncard := ⟨_, by rw [mul_comm]; exact hm.symm⟩
  exact Nat.eq_of_mul_eq_mul_right hpos (hm.trans (Nat.div_mul_cancel hdvd).symm)

/-- For a finite code `C ⊆ ι → R` of strength `1`, every single-coordinate fiber has cardinality
`C.ncard / Fintype.card R` (equivalently `fiber.ncard * Fintype.card R = C.ncard`). -/
theorem ncard_filter_coord_eq_of_hasStrength_one {ι R : Type*} [Finite ι] [Fintype R]
    {C : Set (ι → R)} (hS1 : HasStrength 1 C) (i : ι) (a : R) :
    {c ∈ C | c i = a}.ncard * Fintype.card R = C.ncard := by
  classical
  obtain ⟨μ, hμ⟩ := hS1
  have hfib : ∀ b : R, {c ∈ C | c i = b}.ncard = μ := fun b ↦ by
    have h := (hμ (T := {i}) (Finset.card_singleton i) (fun _ ↦ b)).2
    have hset : {c ∈ C | ∀ j : ({i} : Finset ι), c j = b} = {c ∈ C | c i = b} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun _ ↦
        ⟨fun hc ↦ hc ⟨i, Finset.mem_singleton_self i⟩,
         fun hc ⟨j, hj⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hj; exact hc⟩
    rwa [hset] at h
  have hsum := ncard_filter_coord_sum C i
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [hfib a, mul_comm, hsum]

/-- For finite coordinates and finite alphabet, orthogonal-array strength `2` (`HasStrength 2 C`)
is equivalent to `IsStrengthTwoCode C`. -/
theorem hasStrength_two_iff_isStrengthTwoCode {ι R : Type*} [Finite ι] [Fintype R]
    {C : Set (ι → R)} : HasStrength 2 C ↔ IsStrengthTwoCode C := by
  classical
  constructor
  · rintro ⟨μ, hμ⟩
    rw [isStrengthTwoCode_iff_forall_eq]
    intro i j hij a₁ b₁ a₂ b₂
    have hpair (a b : R) : {c ∈ C | c i = a ∧ c j = b}.ncard = μ := by
      let T : Finset ι := {i, j}
      have hT : T.card = 2 := Finset.card_pair hij
      let u : T → R := fun k ↦ if k.1 = i then a else b
      have hset : {c ∈ C | ∀ k : T, c k = u k} = {c ∈ C | c i = a ∧ c j = b} := by
        ext c
        simp only [Set.mem_ofPred_eq]
        refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ⟨k, hk⟩ ↦ ?_⟩
        · simpa [u] using h ⟨i, Finset.mem_insert_self i {j}⟩
        · simpa [u, hij.symm] using h ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
        · rcases Finset.mem_insert.mp hk with rfl | hk'
          · simp [u, hi]
          · obtain rfl := Finset.mem_singleton.mp hk'
            simp [u, hij.symm, hj]
      have h := (hμ hT u).2
      rwa [hset] at h
    rw [hpair a₁ b₁, hpair a₂ b₂]
  · intro hS2
    refine ⟨C.ncard / Fintype.card R ^ 2, fun T hT u ↦ ?_⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hT
    have hset : {c ∈ C | ∀ k : ({i, j} : Finset ι), c k = u k} =
        {c ∈ C | c i = u ⟨i, Finset.mem_insert_self i {j}⟩ ∧
          c j = u ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩} := by
      ext c
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦
        ⟨fun h ↦ ⟨h ⟨i, Finset.mem_insert_self i {j}⟩,
            h ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩⟩,
         fun ⟨hi, hj⟩ ⟨k, hk⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · obtain rfl := Finset.mem_singleton.mp hk'; exact hj
    rw [hset]
    refine ⟨Set.toFinite _, ?_⟩
    have hm := hS2 hij
      (u ⟨i, Finset.mem_insert_self i {j}⟩)
      (u ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
    have hpos : 0 < Fintype.card R ^ 2 :=
      pow_pos (Fintype.card_pos_iff.mpr ⟨u ⟨i, Finset.mem_insert_self i {j}⟩⟩) 2
    have hdvd : Fintype.card R ^ 2 ∣ C.ncard := ⟨_, by rw [mul_comm]; exact hm.symm⟩
    exact Nat.eq_of_mul_eq_mul_right hpos (hm.trans (Nat.div_mul_cancel hdvd).symm)

end Papers.arxiv_2508_12859
