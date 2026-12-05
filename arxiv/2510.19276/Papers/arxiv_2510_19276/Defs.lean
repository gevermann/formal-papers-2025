module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Quantitative Languages, Weighted Automata, Cost Register Automata, and SREs

Core definitions and Section 3 results for *Stochastic Languages at Sub-stochastic Cost*
(Smayan Agarwal and Aalok Thakkar, `arXiv:2510.19276`, `main.tex:124-293` and `main.tex:636-646`).

We reuse `Cslib.Automata.Weighted.Series` (`List α → ℝ`), `Cslib.Automata.Weighted.Series.mul`
(Cauchy product), and `Cslib.Automata.Weighted.Rep` (weighted finite automata) directly from
`CslibFrontier.Computability.Automata.Weighted.Rep`.

## Main definitions

* `Papers.arxiv_2510_19276.QuantLang`, `massOn`, `totalMass`, `IsFiniteMass`, `IsStochastic`.
* `dirac`, `normalize`, `convexComb`, `cauchyProd`, `nonemptyPow`, `discountedStar`.
* `WFA`, `WFA.IsNonneg`, `WFA.totalMatrix`, `IsRowSubStochastic`, `IsStrictlyRowSubStochastic`,
  `WFA.IsLocallySubStochastic`, `WFA.IsStrictlyLocallySubStochastic`, `WFA.IsLocallyStochastic`,
  `WFA.IsNormalizedLocallyStochastic`, `IsRationalNonneg`, `IsStochasticRational`.
* `CRA`, `CRA.runFrom`, `CRA.run`, `CRA.semantics`, `CRA.HasAffineUpdates`, `CRA.HasLinearUpdates`,
  `CRA.HasAffineOutput`, `CRA.HasLinearOutput`, `CRA.IsAffine`, `CRA.IsLinear`,
  `CRA.IsNonnegAffine`, `CRA.IsNonnegLinear`.
* `SRE`, `SRE.semantics`.

## Main results

* `example_algebraic_hasSum`, `example_algebraic_normalized_isStochastic` (`example-algebraic`).
* `dirac_isStochastic` (`ex:dirac`), `normalize_isStochastic`.
* `convexComb_isStochastic`, `cauchyProd_isStochastic`, `discountedStar_isStochastic`
  (`def:operators`).
* `discountedStar_hasSum_nonemptyPow`, `discountedStar_renewal` (exact infinite-series formula and
  renewal equation for the discounted Kleene star).
-/

public section

namespace Papers.arxiv_2510_19276

open Finset Matrix
open scoped BigOperators ENNReal NNReal

/-! ### Private `ENNReal` summation helper -/

private theorem hasSum_iff_tsum_ofReal_eq {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {s : ℝ} (hs : 0 ≤ s) :
    HasSum f s ↔ (∑' i, ENNReal.ofReal (f i)) = ENNReal.ofReal s := by
  let g : ι → ℝ≥0 := fun i ↦ ⟨f i, hf i⟩
  let r : ℝ≥0 := ⟨s, hs⟩
  have h1 : HasSum f s ↔ HasSum g r :=
    NNReal.hasSum_coe (f := g) (r := r)
  have h2 : HasSum g r ↔ HasSum (fun i ↦ (g i : ℝ≥0∞)) (r : ℝ≥0∞) :=
    ENNReal.hasSum_coe.symm
  have h3 : HasSum (fun i ↦ (g i : ℝ≥0∞)) (r : ℝ≥0∞) ↔
      (∑' i, (g i : ℝ≥0∞)) = (r : ℝ≥0∞) :=
    CompleteLattice.summable.hasSum_iff
  have h4 : (fun i ↦ ENNReal.ofReal (f i)) = fun i ↦ (g i : ℝ≥0∞) := by
    ext i; exact ENNReal.ofReal_eq_coe_nnreal (hf i)
  have h5 : ENNReal.ofReal s = (r : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hs
  rw [h1, h2, h3, h4, h5]

/-! ### Quantitative languages, mass, and stochastic languages -/

section QuantitativeLanguages

variable {α : Type*}

/-- A quantitative language over alphabet `α` is a real-valued function on finite words
(`main.tex:135-136`), reusing `Cslib.Automata.Weighted.Series ℝ α`. -/
abbrev QuantLang (α : Type*) := Cslib.Automata.Weighted.Series ℝ α

/-- The mass of a quantitative language `f` on a language `L ⊆ α*` (`main.tex:139-145`). -/
noncomputable def massOn (L : Set (List α)) (f : QuantLang α) : ℝ :=
  ∑' w : L, f w.1

/-- The total mass of a quantitative language `f` over all words `α*` (`main.tex:144`). -/
noncomputable def totalMass (f : QuantLang α) : ℝ :=
  ∑' w : List α, f w

theorem totalMass_eq_tsum (f : QuantLang α) : totalMass f = ∑' w : List α, f w := by
  rw [totalMass]

/-- A quantitative language is finite-mass if its weight series is summable (`main.tex:147`). -/
def IsFiniteMass (f : QuantLang α) : Prop :=
  Summable f

theorem isFiniteMass_iff {f : QuantLang α} : IsFiniteMass f ↔ Summable f := Iff.rfl

/-- A quantitative language `f : α* → ℝ` is stochastic if `f w ≥ 0` for all `w` and
`∑_{w ∈ α*} f(w) = 1` (`main.tex:159-160`). -/
def IsStochastic (f : QuantLang α) : Prop :=
  (∀ w : List α, 0 ≤ f w) ∧ HasSum f 1

theorem IsStochastic.nonneg {f : QuantLang α} (hf : IsStochastic f) (w : List α) : 0 ≤ f w :=
  hf.1 w

theorem IsStochastic.hasSum {f : QuantLang α} (hf : IsStochastic f) : HasSum f 1 :=
  hf.2

theorem IsStochastic.summable {f : QuantLang α} (hf : IsStochastic f) : Summable f :=
  hf.2.summable

theorem isStochastic_mk {f : QuantLang α} (hnn : ∀ w, 0 ≤ f w) (hsum : HasSum f 1) :
    IsStochastic f :=
  ⟨hnn, hsum⟩

/-- Characterization of `IsStochastic` in terms of `IsFiniteMass` and `totalMass`. -/
theorem isStochastic_iff {f : QuantLang α} :
    IsStochastic f ↔ (∀ w, 0 ≤ f w) ∧ IsFiniteMass f ∧ totalMass f = 1 := by
  constructor
  · rintro ⟨hnn, hsum⟩
    exact ⟨hnn, hsum.summable, hsum.tsum_eq⟩
  · rintro ⟨hnn, hs, htot⟩
    exact ⟨hnn, htot ▸ hs.hasSum⟩

/-- The mass on `Set.univ` equals the total mass. -/
@[simp]
theorem massOn_univ (f : QuantLang α) : massOn Set.univ f = totalMass f := by
  rw [massOn, totalMass, tsum_univ]

/-- The Dirac distribution concentrated at a fixed word `w` (`ex:dirac`, `main.tex:162-172`). -/
noncomputable def dirac (w : List α) : QuantLang α := fun u ↦ by
  classical exact if u = w then 1 else 0

@[simp]
theorem dirac_self (w : List α) : dirac w w = 1 := by
  classical simp [dirac]

theorem dirac_of_ne {w u : List α} (h : u ≠ w) : dirac w u = 0 := by
  classical simp [dirac, h]

theorem dirac_nonneg (w u : List α) : 0 ≤ dirac w u := by
  classical
  by_cases h : u = w
  · simp [dirac, h]
  · simp [dirac, h]

/-- Every Dirac distribution `δ_w` is a stochastic language (`ex:dirac`, `main.tex:162-172`). -/
theorem dirac_isStochastic (w : List α) : IsStochastic (dirac w) := by
  refine ⟨dirac_nonneg w, ?_⟩
  simpa [dirac_self] using hasSum_single w (fun _ h ↦ dirac_of_ne h)

/-- Normalization of a quantitative language by its total mass (`main.tex:174-177`). -/
noncomputable def normalize (f : QuantLang α) : QuantLang α :=
  fun w ↦ f w / totalMass f

theorem normalize_apply (f : QuantLang α) (w : List α) : normalize f w = f w / totalMass f := by
  rw [normalize]

/-- Normalizing a nonnegative finite-mass quantitative language of nonzero mass produces a
stochastic language (`main.tex:175-177`). -/
theorem normalize_isStochastic {f : QuantLang α} (hnn : ∀ w, 0 ≤ f w)
    (hfin : IsFiniteMass f) (hne : totalMass f ≠ 0) : IsStochastic (normalize f) := by
  have hpos : 0 < totalMass f :=
    lt_of_le_of_ne (tsum_nonneg hnn) hne.symm
  refine ⟨fun w ↦ div_nonneg (hnn w) hpos.le, ?_⟩
  have hsum : HasSum (fun w ↦ f w / totalMass f) (totalMass f / totalMass f) :=
    hfin.hasSum.div_const (totalMass f)
  rwa [div_self hne] at hsum

/-! ### Equivalence of words with length-indexed tuples and word-splitting fibers -/

/-- Bijection between finite words `List α` and length-indexed tuples `Σ n : ℕ, Fin n → α`. -/
def listEquivSigmaFin (α : Type*) : List α ≃ Σ n : ℕ, Fin n → α where
  toFun w := ⟨w.length, fun i ↦ w[i]⟩
  invFun p := List.ofFn p.2
  left_inv _ := List.ofFn_getElem
  right_inv := fun ⟨n, v⟩ ↦ by
    have hl : (List.ofFn v).length = n := List.length_ofFn
    refine Sigma.ext hl ?_
    refine Function.hfunext (congrArg Fin hl) fun i j hij ↦ ?_
    have hval : i.1 = j.1 := (Fin.heq_ext_iff hl).mp hij
    have hj : (⟨i.1, hval.symm ▸ j.2⟩ : Fin n) = j := Fin.ext hval
    simp [hj]

/-- Summing a nonnegative function over all words by word length (via `ENNReal` Tonelli). -/
theorem hasSum_list_iff_hasSum_length [Fintype α] {f : QuantLang α}
    (hnn : ∀ w, 0 ≤ f w) {s : ℝ} (hs : 0 ≤ s) :
    HasSum f s ↔ HasSum (fun n : ℕ ↦ ∑ v : Fin n → α, f (List.ofFn v)) s := by
  have hlen_nn : ∀ n : ℕ, 0 ≤ ∑ v : Fin n → α, f (List.ofFn v) :=
    fun n ↦ Finset.sum_nonneg fun v _ ↦ hnn _
  rw [hasSum_iff_tsum_ofReal_eq hnn hs, hasSum_iff_tsum_ofReal_eq hlen_nn hs]
  have heq : (∑' w : List α, ENNReal.ofReal (f w)) =
      ∑' n : ℕ, ENNReal.ofReal (∑ v : Fin n → α, f (List.ofFn v)) := by
    calc (∑' w : List α, ENNReal.ofReal (f w))
        = ∑' p : (Σ n : ℕ, Fin n → α), ENNReal.ofReal (f (List.ofFn p.2)) := by
          rw [← (listEquivSigmaFin α).symm.tsum_eq]
          rfl
      _ = ∑' n : ℕ, ∑' v : Fin n → α, ENNReal.ofReal (f (List.ofFn v)) :=
          tsum_sigma (f := fun n (v : Fin n → α) ↦ ENNReal.ofReal (f (List.ofFn v)))
      _ = ∑' n : ℕ, ∑ v : Fin n → α, ENNReal.ofReal (f (List.ofFn v)) := by
          congr 1; ext n; exact tsum_fintype _
      _ = ∑' n : ℕ, ENNReal.ofReal (∑ v : Fin n → α, f (List.ofFn v)) := by
          congr 1; ext n
          rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hnn _]
  rw [heq]

/-- Summability of a nonnegative quantitative language is equivalent to summability of the
length-grouped sums. -/
theorem summable_list_iff_summable_length [Fintype α] {f : QuantLang α}
    (hnn : ∀ w, 0 ≤ f w) :
    Summable f ↔ Summable (fun n : ℕ ↦ ∑ v : Fin n → α, f (List.ofFn v)) := by
  constructor
  · intro hf
    exact ((hasSum_list_iff_hasSum_length hnn (tsum_nonneg hnn)).mp hf.hasSum).summable
  · intro hf
    have hlen_nn : ∀ n : ℕ, 0 ≤ ∑ v : Fin n → α, f (List.ofFn v) :=
      fun n ↦ Finset.sum_nonneg fun v _ ↦ hnn _
    exact ((hasSum_list_iff_hasSum_length hnn (tsum_nonneg hlen_nn)).mpr hf.hasSum).summable

/-- Example `example-algebraic` (`main.tex:150-157`): over a two-letter alphabet `Bool`,
`f(w) = 1 / ((|w| + 1)^2 * 2^{|w|})` has total mass `π^2 / 6`. -/
noncomputable def exampleAlgebraicLang : QuantLang Bool :=
  fun w ↦ 1 / (((w.length : ℝ) + 1) ^ 2 * 2 ^ w.length)

theorem example_algebraic_hasSum : HasSum exampleAlgebraicLang (Real.pi ^ 2 / 6) := by
  have hnn : ∀ w : List Bool, 0 ≤ exampleAlgebraicLang w := fun w ↦ by
    dsimp [exampleAlgebraicLang]; positivity
  rw [hasSum_list_iff_hasSum_length hnn (by positivity)]
  have hlen : (fun n : ℕ ↦ ∑ v : Fin n → Bool, exampleAlgebraicLang (List.ofFn v)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    ext n
    simp only [exampleAlgebraicLang, List.length_ofFn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp [h2]
  rw [hlen]
  have hzeta := hasSum_zeta_two
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hzeta
  simpa using hshift

/-- Example (`main.tex:174-177`): normalizing `exampleAlgebraicLang` yields a stochastic language.
-/
theorem example_algebraic_normalized_isStochastic :
    IsStochastic (normalize exampleAlgebraicLang) := by
  have hnn : ∀ w : List Bool, 0 ≤ exampleAlgebraicLang w := fun w ↦ by
    dsimp [exampleAlgebraicLang]; positivity
  have hsum := example_algebraic_hasSum
  have htot : totalMass exampleAlgebraicLang = Real.pi ^ 2 / 6 := hsum.tsum_eq
  have hne : totalMass exampleAlgebraicLang ≠ 0 := by
    rw [htot]; positivity
  exact normalize_isStochastic hnn hsum.summable hne

/-! ### Operations on stochastic languages (`def:operators`, `main.tex:179-198`) -/

/-- Convex combination `lam f₁ + (1 - lam) f₂` of two quantitative languages (`main.tex:183-186`).
-/
def convexComb (lam : ℝ) (f₁ f₂ : QuantLang α) : QuantLang α :=
  fun w ↦ lam * f₁ w + (1 - lam) * f₂ w

theorem convexComb_apply (lam : ℝ) (f₁ f₂ : QuantLang α) (w : List α) :
    convexComb lam f₁ f₂ w = lam * f₁ w + (1 - lam) * f₂ w := by
  rw [convexComb]

/-- Cauchy product `f₁ · f₂` of quantitative languages (`main.tex:187-190`), reusing
`Cslib.Automata.Weighted.Series.mul`. -/
abbrev cauchyProd (f₁ f₂ : QuantLang α) : QuantLang α :=
  Cslib.Automata.Weighted.Series.mul f₁ f₂

/-- Pointwise formula for the Cauchy product `cauchyProd f₁ f₂ w`. -/
theorem cauchyProd_apply (f₁ f₂ : QuantLang α) (w : List α) :
    cauchyProd f₁ f₂ w = ∑ i ∈ Finset.range (w.length + 1), f₁ (w.take i) * f₂ (w.drop i) := by
  rw [cauchyProd, Cslib.Automata.Weighted.Series.mul]

/-- Bijection between pairs of words `(u, v)` and pairs `⟨w, k⟩` of a word `w = u ++ v` together
with the split index `k = u.length ≤ w.length`. -/
def wordSplitEquiv (α : Type*) : (List α × List α) ≃ Σ w : List α, Fin (w.length + 1) where
  toFun p := ⟨p.1 ++ p.2, ⟨p.1.length, by simp⟩⟩
  invFun s := (s.1.take s.2.1, s.1.drop s.2.1)
  left_inv := fun ⟨u, v⟩ ↦ by simp
  right_inv := fun ⟨w, ⟨k, hk⟩⟩ ↦ by
    have hk' : k ≤ w.length := Nat.lt_succ_iff.mp hk
    refine Sigma.ext (List.take_append_drop k w) ?_
    exact (Fin.heq_ext_iff (by simp [List.take_append_drop])).mpr (List.length_take_of_le hk')

/-- Stochastic languages are closed under convex combinations (`def:operators`, `main.tex:183-186`).
-/
theorem convexComb_isStochastic {f₁ f₂ : QuantLang α} {lam : ℝ}
    (h₁ : IsStochastic f₁) (h₂ : IsStochastic f₂) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsStochastic (convexComb lam f₁ f₂) := by
  refine ⟨fun w ↦ add_nonneg (mul_nonneg hlam.1 (h₁.1 w))
    (mul_nonneg (sub_nonneg.mpr hlam.2) (h₂.1 w)), ?_⟩
  have hsum := (h₁.2.mul_left lam).add (h₂.2.mul_left (1 - lam))
  have hone : lam * 1 + (1 - lam) * 1 = 1 := by ring
  rw [hone] at hsum
  exact hsum

/-- Nonnegativity of the Cauchy product of nonnegative quantitative languages. -/
theorem cauchyProd_nonneg {f₁ f₂ : QuantLang α} (h₁ : ∀ w, 0 ≤ f₁ w) (h₂ : ∀ w, 0 ≤ f₂ w)
    (w : List α) : 0 ≤ cauchyProd f₁ f₂ w :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (h₁ _) (h₂ _)

/-- Total mass of the Cauchy product of two nonnegative summable languages equals the product of
their total masses. -/
theorem hasSum_cauchyProd {f₁ f₂ : QuantLang α} {s₁ s₂ : ℝ}
    (h₁nn : ∀ w, 0 ≤ f₁ w) (h₂nn : ∀ w, 0 ≤ f₂ w)
    (h₁ : HasSum f₁ s₁) (h₂ : HasSum f₂ s₂) :
    HasSum (cauchyProd f₁ f₂) (s₁ * s₂) := by
  have hs₁ : 0 ≤ s₁ := h₁.nonneg h₁nn
  have hs₂ : 0 ≤ s₂ := h₂.nonneg h₂nn
  rw [hasSum_iff_tsum_ofReal_eq (cauchyProd_nonneg h₁nn h₂nn) (mul_nonneg hs₁ hs₂)]
  have hprod : (∑' p : List α × List α, ENNReal.ofReal (f₁ p.1 * f₂ p.2)) =
      ENNReal.ofReal (s₁ * s₂) := by
    calc (∑' p : List α × List α, ENNReal.ofReal (f₁ p.1 * f₂ p.2))
        = ∑' u : List α, ∑' v : List α, ENNReal.ofReal (f₁ u) * ENNReal.ofReal (f₂ v) := by
          rw [tsum_prod']
          congr 1; ext u; congr 1; ext v
          exact ENNReal.ofReal_mul (h₁nn u)
      _ = (∑' u : List α, ENNReal.ofReal (f₁ u)) * (∑' v : List α, ENNReal.ofReal (f₂ v)) := by
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal s₁ * ENNReal.ofReal s₂ := by
          rw [(hasSum_iff_tsum_ofReal_eq h₁nn hs₁).mp h₁,
            (hasSum_iff_tsum_ofReal_eq h₂nn hs₂).mp h₂]
      _ = ENNReal.ofReal (s₁ * s₂) := (ENNReal.ofReal_mul hs₁).symm
  rw [← hprod]
  calc (∑' w : List α, ENNReal.ofReal (cauchyProd f₁ f₂ w))
      = ∑' w : List α, ∑ k : Fin (w.length + 1),
          ENNReal.ofReal (f₁ (w.take k.1) * f₂ (w.drop k.1)) := by
        congr 1; ext w
        rw [cauchyProd, Cslib.Automata.Weighted.Series.mul,
          ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (h₁nn _) (h₂nn _)),
          ← Fin.sum_univ_eq_sum_range]
    _ = ∑' w : List α, ∑' k : Fin (w.length + 1),
          ENNReal.ofReal (f₁ (w.take k.1) * f₂ (w.drop k.1)) := by
        congr 1; ext w; exact (tsum_fintype _).symm
    _ = ∑' s : (Σ w : List α, Fin (w.length + 1)),
          ENNReal.ofReal (f₁ (s.1.take s.2.1) * f₂ (s.1.drop s.2.1)) :=
        (tsum_sigma (f := fun (w : List α) (k : Fin (w.length + 1)) ↦
          ENNReal.ofReal (f₁ (w.take k.1) * f₂ (w.drop k.1)))).symm
    _ = ∑' p : List α × List α, ENNReal.ofReal (f₁ p.1 * f₂ p.2) := by
        rw [← (wordSplitEquiv α).tsum_eq]
        congr 1; ext ⟨u, v⟩
        simp [wordSplitEquiv]

/-- Stochastic languages are closed under Cauchy product (`def:operators`, `main.tex:187-190`). -/
theorem cauchyProd_isStochastic {f₁ f₂ : QuantLang α}
    (h₁ : IsStochastic f₁) (h₂ : IsStochastic f₂) :
    IsStochastic (cauchyProd f₁ f₂) := by
  refine ⟨cauchyProd_nonneg h₁.1 h₂.1, ?_⟩
  simpa using hasSum_cauchyProd h₁.1 h₂.1 h₁.2 h₂.2

/-- The `k`-fold Cauchy power restricted to nonempty factors (`w₁, ..., w_k ∈ α⁺`). -/
def nonemptyPow (f : QuantLang α) : ℕ → QuantLang α
  | 0 => fun w ↦ if w = [] then 1 else 0
  | k + 1 => fun w ↦
      ∑ i ∈ Finset.Ico 1 (w.length + 1), f (w.take i) * nonemptyPow f k (w.drop i)

@[simp]
theorem nonemptyPow_zero (f : QuantLang α) (w : List α) :
    nonemptyPow f 0 w = if w = [] then 1 else 0 := by
  rw [nonemptyPow]

theorem nonemptyPow_succ (f : QuantLang α) (k : ℕ) (w : List α) :
    nonemptyPow f (k + 1) w =
      ∑ i ∈ Finset.Ico 1 (w.length + 1), f (w.take i) * nonemptyPow f k (w.drop i) := by
  rw [nonemptyPow]

theorem nonemptyPow_one (f : QuantLang α) (w : List α) :
    nonemptyPow f 1 w = if w = [] then 0 else f w := by
  rw [nonemptyPow_succ]
  cases w with
  | nil => simp
  | cons a w' =>
    have hmem : (a :: w').length ∈ Finset.Ico 1 ((a :: w').length + 1) := by simp
    rw [Finset.sum_eq_single (a :: w').length]
    · simp
    · intro i hi hne
      have hle : i ≤ (a :: w').length := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      have hlt : i < (a :: w').length := lt_of_le_of_ne hle hne
      have hdrop : (a :: w').drop i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        rw [List.length_drop, List.length_nil] at hlen
        omega
      simp [nonemptyPow_zero, hdrop]
    · intro habs; exact (habs hmem).elim

theorem nonemptyPow_nonneg {f : QuantLang α} (hnn : ∀ w, 0 ≤ f w) (k : ℕ) (w : List α) :
    0 ≤ nonemptyPow f k w := by
  induction k generalizing w with
  | zero =>
    rw [nonemptyPow_zero]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [nonemptyPow_succ]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn _) (ih _)

theorem nonemptyPow_eq_zero_of_length_lt (f : QuantLang α) {k : ℕ} {w : List α}
    (h : w.length < k) : nonemptyPow f k w = 0 := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [nonemptyPow_succ]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi2 : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hdrop : (w.drop i).length < k := by
      rw [List.length_drop]; omega
    rw [ih hdrop, mul_zero]

theorem nonemptyPow_succ_eq_cauchyProd {f : QuantLang α} (heps : f [] = 0) (k : ℕ) :
    nonemptyPow f (k + 1) = cauchyProd f (nonemptyPow f k) := by
  funext w
  rw [nonemptyPow_succ, cauchyProd, Cslib.Automata.Weighted.Series.mul]
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ w.length)]
  rw [Finset.sum_insert (by simp)]
  simp [heps]

theorem hasSum_nonemptyPow {f : QuantLang α} {s : ℝ} (hnn : ∀ w, 0 ≤ f w)
    (heps : f [] = 0) (hs : HasSum f s) (k : ℕ) (hk : 1 ≤ k) :
    HasSum (nonemptyPow f k) (s ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [add_comm]
  induction m with
  | zero =>
    have h1 : nonemptyPow f 1 = f := by
      funext w
      rw [nonemptyPow_one]
      split_ifs with h
      · subst h; exact heps.symm
      · rfl
    simpa [h1] using hs
  | succ m ih =>
    rw [nonemptyPow_succ_eq_cauchyProd heps (m + 1), pow_succ']
    exact hasSum_cauchyProd hnn (nonemptyPow_nonneg hnn (m + 1)) hs ih

/-- The discounted Kleene star `f^*_p` (`def:operators`, `main.tex:191-195`). Since every nonempty
decomposition of `w` has at most `w.length` factors, the infinite series over `k ≥ 1` reduces
pointwise to a finite sum over `1 ≤ k ≤ w.length`. -/
def discountedStar (p : ℝ) (f : QuantLang α) : QuantLang α := fun w ↦
  ∑ k ∈ Finset.Icc 1 w.length, p * (1 - p) ^ (k - 1) * nonemptyPow f k w

theorem discountedStar_apply (p : ℝ) (f : QuantLang α) (w : List α) :
    discountedStar p f w = ∑ k ∈ Finset.Icc 1 w.length, p * (1 - p) ^ (k - 1) * nonemptyPow f k w :=
  by rw [discountedStar]

@[simp]
theorem discountedStar_nil (p : ℝ) (f : QuantLang α) : discountedStar p f [] = 0 := by
  simp [discountedStar]

theorem discountedStar_nonneg {p : ℝ} {f : QuantLang α} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hnn : ∀ w, 0 ≤ f w) (w : List α) : 0 ≤ discountedStar p f w := by
  rw [discountedStar]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (mul_nonneg hp.1 (pow_nonneg (sub_nonneg.mpr hp.2) _))
    (nonemptyPow_nonneg hnn k w)

/-- Pointwise infinite-series formula for `discountedStar` (`main.tex:193`):
`f^*_p(w) = ∑_{k=0}^∞ p (1 - p)^k nonemptyPow f (k + 1) w`. -/
theorem discountedStar_hasSum_nonemptyPow (p : ℝ) (f : QuantLang α) (w : List α) :
    HasSum (fun k : ℕ ↦ p * (1 - p) ^ k * nonemptyPow f (k + 1) w) (discountedStar p f w) := by
  have hfin : ∀ k ∉ Finset.range w.length,
      p * (1 - p) ^ k * nonemptyPow f (k + 1) w = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hlt : w.length < k + 1 := by omega
    rw [nonemptyPow_eq_zero_of_length_lt f hlt, mul_zero]
  have hbij : ∑ k ∈ Finset.range w.length, p * (1 - p) ^ k * nonemptyPow f (k + 1) w =
      discountedStar p f w := by
    rw [discountedStar]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp
  rw [← hbij]
  exact hasSum_sum_of_ne_finset_zero hfin

/-- Renewal equation for `discountedStar`: for `f [] = 0` and any `w`,
`f^*_p(w) = p f(w) + (1 - p) (f · f^*_p)(w)`. -/
theorem discountedStar_renewal (p : ℝ) {f : QuantLang α} (heps : f [] = 0) (w : List α) :
    discountedStar p f w = p * f w + (1 - p) * cauchyProd f (discountedStar p f) w := by
  cases w with
  | nil =>
    simp [discountedStar_nil, cauchyProd, Cslib.Automata.Weighted.Series.mul, heps]
  | cons a w' =>
    set w := a :: w'
    have hne : w ≠ [] := List.cons_ne_nil a w'
    have hlen : 1 ≤ w.length := by simp [w]
    rw [discountedStar]
    have hsplit : Finset.Icc 1 w.length = insert 1 (Finset.Icc 2 w.length) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : p * (1 - p) ^ (1 - 1) * nonemptyPow f 1 w = p * f w := by
      rw [nonemptyPow_one]; simp [hne]
    rw [h1]
    congr 1
    have hshift : ∑ k ∈ Finset.Icc 2 w.length, p * (1 - p) ^ (k - 1) * nonemptyPow f k w =
        (1 - p) * ∑ m ∈ Finset.Icc 1 (w.length - 1),
          p * (1 - p) ^ (m - 1) * nonemptyPow f (m + 1) w := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkm : k - 1 + 1 = k := by omega
        have hpow : (1 - p) ^ (k - 1) = (1 - p) * (1 - p) ^ (k - 1 - 1) := by
          conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega]
          rw [pow_succ']
        rw [hkm, hpow]
        ring
    rw [hshift]
    congr 1
    calc ∑ m ∈ Finset.Icc 1 (w.length - 1), p * (1 - p) ^ (m - 1) * nonemptyPow f (m + 1) w
        = ∑ m ∈ Finset.Icc 1 (w.length - 1),
            ∑ i ∈ Finset.range (w.length + 1),
              p * (1 - p) ^ (m - 1) * (f (w.take i) * nonemptyPow f m (w.drop i)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [nonemptyPow_succ_eq_cauchyProd heps m, cauchyProd,
            Cslib.Automata.Weighted.Series.mul, Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (w.length + 1),
            f (w.take i) * ∑ m ∈ Finset.Icc 1 (w.length - 1),
              p * (1 - p) ^ (m - 1) * nonemptyPow f m (w.drop i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * discountedStar p f (w.drop i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          by_cases hi0 : i = 0
          · subst hi0; simp [heps]
          · congr 1
            rw [discountedStar]
            have hdrople : (w.drop i).length ≤ w.length - 1 := by
              rw [List.length_drop]; omega
            refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hdrople) fun m hm hnot ↦ ?_).symm
            rw [Finset.mem_Icc] at hm hnot
            have hlt : (w.drop i).length < m := by omega
            rw [nonemptyPow_eq_zero_of_length_lt f hlt, mul_zero]
      _ = cauchyProd f (discountedStar p f) w := rfl

/-- Total mass of `discountedStar p f` for a nonnegative `ε`-free language `f` of total mass `s`
with `(1 - p) * s < 1` is `p * s / (1 - (1 - p) * s)`. -/
theorem hasSum_discountedStar {p : ℝ} {f : QuantLang α} {s : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnn : ∀ w, 0 ≤ f w) (heps : f [] = 0)
    (hs : HasSum f s) (hcontract : (1 - p) * s < 1) :
    HasSum (discountedStar p f) (p * s / (1 - (1 - p) * s)) := by
  have hp0 : 0 ≤ p := hp.1.le
  have hs0 : 0 ≤ s := hs.nonneg hnn
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1p0 : 0 ≤ 1 - p := h1p.le
  have hden : 0 < 1 - (1 - p) * s := sub_pos.mpr hcontract
  have hval_nn : 0 ≤ p * s / (1 - (1 - p) * s) := div_nonneg (mul_nonneg hp0 hs0) hden.le
  rw [hasSum_iff_tsum_ofReal_eq (discountedStar_nonneg ⟨hp0, hp.2.le⟩ hnn) hval_nn]
  have hterm_nn : ∀ (w : List α) (k : ℕ), 0 ≤ p * (1 - p) ^ k * nonemptyPow f (k + 1) w :=
    fun w k ↦ mul_nonneg (mul_nonneg hp0 (pow_nonneg h1p0 k))
      (nonemptyPow_nonneg hnn (k + 1) w)
  have hinner : ∀ k : ℕ,
      (∑' w : List α, ENNReal.ofReal (p * (1 - p) ^ k * nonemptyPow f (k + 1) w)) =
        ENNReal.ofReal (p * s * ((1 - p) * s) ^ k) := by
    intro k
    have h1 := hasSum_nonemptyPow hnn heps hs (k + 1) (Nat.succ_pos k)
    have h2 : HasSum (fun w ↦ p * (1 - p) ^ k * nonemptyPow f (k + 1) w)
        (p * (1 - p) ^ k * s ^ (k + 1)) := h1.mul_left _
    have h3 : p * (1 - p) ^ k * s ^ (k + 1) = p * s * ((1 - p) * s) ^ k := by
      rw [mul_pow, pow_succ]; ring
    rw [h3] at h2
    exact (hasSum_iff_tsum_ofReal_eq (fun w ↦ hterm_nn w k)
      (mul_nonneg (mul_nonneg hp0 hs0) (pow_nonneg (mul_nonneg h1p0 hs0) k))).mp h2
  calc (∑' w : List α, ENNReal.ofReal (discountedStar p f w))
      = ∑' w : List α, ∑' k : ℕ, ENNReal.ofReal (p * (1 - p) ^ k * nonemptyPow f (k + 1) w) := by
        congr 1; ext w
        exact ((hasSum_iff_tsum_ofReal_eq (hterm_nn w)
          (discountedStar_nonneg ⟨hp0, hp.2.le⟩ hnn w)).mp
          (discountedStar_hasSum_nonemptyPow p f w)).symm
    _ = ∑' k : ℕ, ∑' w : List α,
          ENNReal.ofReal (p * (1 - p) ^ k * nonemptyPow f (k + 1) w) := tsum_comm
    _ = ∑' k : ℕ, ENNReal.ofReal (p * s * ((1 - p) * s) ^ k) := by
        congr 1; ext k; exact hinner k
    _ = ENNReal.ofReal (p * s / (1 - (1 - p) * s)) := by
        have hgeom : HasSum (fun k : ℕ ↦ p * s * ((1 - p) * s) ^ k)
            (p * s * (1 - (1 - p) * s)⁻¹) :=
          (hasSum_geometric_of_lt_one (mul_nonneg h1p0 hs0) hcontract).mul_left (p * s)
        rw [← div_eq_mul_inv] at hgeom
        exact (hasSum_iff_tsum_ofReal_eq
          (fun k ↦ mul_nonneg (mul_nonneg hp0 hs0) (pow_nonneg (mul_nonneg h1p0 hs0) k))
          hval_nn).mp hgeom

/-- Stochastic languages with `f [] = 0` are closed under the discounted Kleene star
(`def:operators`, `main.tex:191-198`). -/
theorem discountedStar_isStochastic {p : ℝ} {f : QuantLang α}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hf : IsStochastic f) (heps : f [] = 0) :
    IsStochastic (discountedStar p f) := by
  refine ⟨discountedStar_nonneg ⟨hp.1.le, hp.2.le⟩ hf.1, ?_⟩
  have hsum := hasSum_discountedStar hp hf.1 heps hf.2 (by linarith [hp.1])
  have hval : p * 1 / (1 - (1 - p) * 1) = 1 := by
    have hpne : p ≠ 0 := hp.1.ne'
    field_simp [hpne]
    ring
  rwa [hval] at hsum

end QuantitativeLanguages

/-! ### Matrix sub-stochasticity, WFAs, CRAs, and SREs -/

section AutomataAndSRE

variable {α Q X : Type*}

/-- A real square matrix `A` is row sub-stochastic if it is entrywise nonnegative and every row
sums to at most `1` (`main.tex:283`). -/
def IsRowSubStochastic [Fintype Q] (A : Matrix Q Q ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j : Q, A i j ≤ 1

theorem isRowSubStochastic_iff [Fintype Q] {A : Matrix Q Q ℝ} :
    IsRowSubStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j : Q, A i j ≤ 1 := Iff.rfl

/-- A real square matrix `A` is strictly row sub-stochastic if it is row sub-stochastic and some
row sum is strictly less than `1` (`main.tex:283`). -/
def IsStrictlyRowSubStochastic [Fintype Q] (A : Matrix Q Q ℝ) : Prop :=
  IsRowSubStochastic A ∧ ∃ i : Q, ∑ j : Q, A i j < 1

theorem isStrictlyRowSubStochastic_iff [Fintype Q] {A : Matrix Q Q ℝ} :
    IsStrictlyRowSubStochastic A ↔ IsRowSubStochastic A ∧ ∃ i : Q, ∑ j : Q, A i j < 1 := Iff.rfl

/-- A real-valued weighted finite automaton (WFA) over alphabet `α` and state set `Q`
(`main.tex:206-221`), reusing `Cslib.Automata.Weighted.Rep ℝ α Q`. -/
abbrev WFA (α Q : Type*) := Cslib.Automata.Weighted.Rep ℝ α Q

/-- A WFA is nonnegative (defined over `(ℝ≥0, +, ·, 0, 1)`) if all initial, transition, and final
weights are nonnegative. -/
def WFA.IsNonneg (W : WFA α Q) : Prop :=
  (∀ q, 0 ≤ W.lam q) ∧ (∀ a p q, 0 ≤ W.mu a p q) ∧ (∀ q, 0 ≤ W.gam q)

theorem WFA.isNonneg_iff {W : WFA α Q} :
    W.IsNonneg ↔ (∀ q, 0 ≤ W.lam q) ∧ (∀ a p q, 0 ≤ W.mu a p q) ∧ (∀ q, 0 ≤ W.gam q) := Iff.rfl

/-- The combined transition matrix `M = ∑_{σ ∈ α} M_σ` of a WFA (`main.tex:474`, `main.tex:579`). -/
def WFA.totalMatrix [Fintype α] (W : WFA α Q) : Matrix Q Q ℝ :=
  ∑ a : α, W.mu a

theorem WFA.totalMatrix_eq [Fintype α] (W : WFA α Q) : W.totalMatrix = ∑ a : α, W.mu a := by
  rw [WFA.totalMatrix]

theorem WFA.totalMatrix_apply [Fintype α] (W : WFA α Q) (p q : Q) :
    W.totalMatrix p q = ∑ a : α, W.mu a p q := by
  rw [WFA.totalMatrix_eq, Matrix.sum_apply]

/-- A nonnegative WFA is locally sub-stochastic if its combined transition matrix `M = ∑_σ M_σ`
is row sub-stochastic (`main.tex:546-548`, `main.tex:590-591`). -/
def WFA.IsLocallySubStochastic [Fintype α] [Fintype Q] (W : WFA α Q) : Prop :=
  W.IsNonneg ∧ IsRowSubStochastic W.totalMatrix

theorem WFA.isLocallySubStochastic_iff [Fintype α] [Fintype Q] {W : WFA α Q} :
    W.IsLocallySubStochastic ↔ W.IsNonneg ∧ IsRowSubStochastic W.totalMatrix := Iff.rfl

/-- A nonnegative WFA is strictly locally sub-stochastic if its combined transition matrix is
strictly row sub-stochastic (`main.tex:558`). -/
def WFA.IsStrictlyLocallySubStochastic [Fintype α] [Fintype Q] (W : WFA α Q) : Prop :=
  W.IsNonneg ∧ IsStrictlyRowSubStochastic W.totalMatrix

theorem WFA.isStrictlyLocallySubStochastic_iff [Fintype α] [Fintype Q] {W : WFA α Q} :
    W.IsStrictlyLocallySubStochastic ↔ W.IsNonneg ∧ IsStrictlyRowSubStochastic W.totalMatrix :=
  Iff.rfl

/-- A nonnegative WFA is locally stochastic if at every state `q`, the outgoing transition weights
plus final weight `μ(q)` sum to `1` (`lemma: SRE-to-automata`, `main.tex:692-724`). -/
def WFA.IsLocallyStochastic [Fintype α] [Fintype Q] (W : WFA α Q) : Prop :=
  W.IsNonneg ∧ ∀ q : Q, (∑ a : α, ∑ q' : Q, W.mu a q q') + W.gam q = 1

theorem WFA.isLocallyStochastic_iff [Fintype α] [Fintype Q] {W : WFA α Q} :
    W.IsLocallyStochastic ↔
      W.IsNonneg ∧ ∀ q : Q, (∑ a : α, ∑ q' : Q, W.mu a q q') + W.gam q = 1 := Iff.rfl

/-- A normalized locally stochastic WFA is locally stochastic and has initial weights summing
to `1`. -/
def WFA.IsNormalizedLocallyStochastic [Fintype α] [Fintype Q] (W : WFA α Q) : Prop :=
  W.IsLocallyStochastic ∧ ∑ q : Q, W.lam q = 1

theorem WFA.isNormalizedLocallyStochastic_iff [Fintype α] [Fintype Q] {W : WFA α Q} :
    W.IsNormalizedLocallyStochastic ↔ W.IsLocallyStochastic ∧ ∑ q : Q, W.lam q = 1 := Iff.rfl

/-- Nonnegativity of `W.tail w q` for a nonnegative WFA. -/
theorem WFA.tail_nonneg [Fintype Q] {W : WFA α Q} (hW : W.IsNonneg) (w : List α) (q : Q) :
    0 ≤ W.tail w q := by
  induction w generalizing q with
  | nil => exact hW.2.2 q
  | cons a w ih =>
    simp only [Cslib.Automata.Weighted.Rep.tail, mulVec, dotProduct]
    exact Finset.sum_nonneg fun q' _ ↦ mul_nonneg (hW.2.1 a q q') (ih q')

/-- Nonnegativity of `W.series w` for a nonnegative WFA. -/
theorem WFA.series_nonneg [Fintype Q] {W : WFA α Q} (hW : W.IsNonneg) (w : List α) :
    0 ≤ W.series w := by
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hW.1 q) (W.tail_nonneg hW w q)

/-- Reindexing a WFA along a state equivalence `e : Q₁ ≃ Q₂`. -/
def WFA.reindex (W : WFA α Q) {Q' : Type*} (e : Q ≃ Q') : WFA α Q' where
  lam q' := W.lam (e.symm q')
  mu a := Matrix.of fun p' q' ↦ W.mu a (e.symm p') (e.symm q')
  gam q' := W.gam (e.symm q')

theorem WFA.reindex_lam (W : WFA α Q) {Q' : Type*} (e : Q ≃ Q') (q' : Q') :
    (W.reindex e).lam q' = W.lam (e.symm q') := by
  rw [WFA.reindex]

theorem WFA.reindex_mu (W : WFA α Q) {Q' : Type*} (e : Q ≃ Q') (a : α) (p' q' : Q') :
    (W.reindex e).mu a p' q' = W.mu a (e.symm p') (e.symm q') := by
  rw [WFA.reindex]; rfl

theorem WFA.reindex_gam (W : WFA α Q) {Q' : Type*} (e : Q ≃ Q') (q' : Q') :
    (W.reindex e).gam q' = W.gam (e.symm q') := by
  rw [WFA.reindex]

theorem WFA.reindex_isNonneg {W : WFA α Q} (hW : W.IsNonneg) {Q' : Type*} (e : Q ≃ Q') :
    (W.reindex e).IsNonneg :=
  ⟨fun _ ↦ hW.1 _, fun a _ _ ↦ hW.2.1 a _ _, fun _ ↦ hW.2.2 _⟩

theorem WFA.reindex_tail [Fintype Q] {Q' : Type*} [Fintype Q']
    (W : WFA α Q) (e : Q ≃ Q') (w : List α) (q' : Q') :
    (W.reindex e).tail w q' = W.tail w (e.symm q') := by
  induction w generalizing q' with
  | nil => rfl
  | cons a w ih =>
    rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
    simp only [mulVec, dotProduct]
    have hmu : ∀ x : Q', (W.reindex e).mu a q' x = W.mu a (e.symm q') (e.symm x) := fun _ ↦ rfl
    have hsum : ∑ x : Q', (W.reindex e).mu a q' x * (W.reindex e).tail w x =
        ∑ x : Q', W.mu a (e.symm q') (e.symm x) * W.tail w (e.symm x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hmu x, ih x]
    rw [hsum]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

theorem WFA.reindex_series [Fintype Q] {Q' : Type*} [Fintype Q']
    (W : WFA α Q) (e : Q ≃ Q') (w : List α) :
    (W.reindex e).series w = W.series w := by
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct]
  have hsum : ∑ x : Q', (W.reindex e).lam x * (W.reindex e).tail w x =
      ∑ x : Q', W.lam (e.symm x) * W.tail w (e.symm x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [W.reindex_tail e w x]; rfl
  rw [hsum]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- A quantitative language is rational over `ℝ≥0` if it is realized by some finite-state
nonnegative WFA (`main.tex:223`). -/
def IsRationalNonneg (f : QuantLang α) : Prop :=
  ∃ (n : ℕ) (W : WFA α (Fin n)), W.IsNonneg ∧ W.series = f

theorem isRationalNonneg_iff {f : QuantLang α} :
    IsRationalNonneg f ↔ ∃ (n : ℕ) (W : WFA α (Fin n)), W.IsNonneg ∧ W.series = f := Iff.rfl

/-- A quantitative language belongs to `S^{rat}_{ℝ≥0}(α*)` if it is both stochastic and rational
over `ℝ≥0` (`main.tex:55`, `main.tex:223`). -/
def IsStochasticRational (f : QuantLang α) : Prop :=
  IsStochastic f ∧ IsRationalNonneg f

theorem isStochasticRational_iff {f : QuantLang α} :
    IsStochasticRational f ↔ IsStochastic f ∧ IsRationalNonneg f := Iff.rfl

/-- Any finite-state nonnegative WFA (on any `[Fintype Q]`) realizes a rational nonnegative
language. -/
theorem isRationalNonneg_of_wfa [Fintype Q] (W : WFA α Q) (hW : W.IsNonneg) :
    IsRationalNonneg W.series := by
  classical
  let e := Fintype.equivFin Q
  exact ⟨Fintype.card Q, W.reindex e, W.reindex_isNonneg hW e, funext (W.reindex_series e)⟩

/-- A real-valued Cost Register Automaton (CRA) (`main.tex:229-246`). -/
@[ext]
structure CRA (α Q X : Type*) where
  /-- Initial state `q₀ ∈ Q`. -/
  initState : Q
  /-- Initial register valuation `x₀ : X → ℝ`. -/
  initVal : X → ℝ
  /-- Deterministic state transition function `δ : Q → α → Q`. -/
  trans : Q → α → Q
  /-- Register update function `f : Q → α → (X → ℝ) → (X → ℝ)`. -/
  update : Q → α → (X → ℝ) → (X → ℝ)
  /-- Output function `μ : Q → (X → ℝ) → ℝ`. -/
  output : Q → (X → ℝ) → ℝ

/-- Run a CRA from state `q` and register valuation `x` on a word `w` (`main.tex:244-245`). -/
def CRA.runFrom (A : CRA α Q X) : Q → (X → ℝ) → List α → Q × (X → ℝ)
  | q, x, [] => (q, x)
  | q, x, a :: w => A.runFrom (A.trans q a) (A.update q a x) w

/-- Run a CRA from its initial configuration on a word `w`. -/
def CRA.run (A : CRA α Q X) (w : List α) : Q × (X → ℝ) :=
  A.runFrom A.initState A.initVal w

theorem CRA.run_eq (A : CRA α Q X) (w : List α) :
    A.run w = A.runFrom A.initState A.initVal w := by
  rw [CRA.run]

/-- Quantitative language semantics `⟦𝒜⟧` of a CRA (`main.tex:240-245`). -/
def CRA.semantics (A : CRA α Q X) : QuantLang α :=
  fun w ↦ let cfg := A.run w; A.output cfg.1 cfg.2

theorem CRA.semantics_apply (A : CRA α Q X) (w : List α) :
    A.semantics w = A.output (A.run w).1 (A.run w).2 := by
  rw [CRA.semantics]

@[simp]
theorem CRA.runFrom_nil (A : CRA α Q X) (q : Q) (x : X → ℝ) :
    A.runFrom q x [] = (q, x) := by
  rw [CRA.runFrom]

@[simp]
theorem CRA.runFrom_cons (A : CRA α Q X) (q : Q) (x : X → ℝ) (a : α) (w : List α) :
    A.runFrom q x (a :: w) = A.runFrom (A.trans q a) (A.update q a x) w := by
  rw [CRA.runFrom]

theorem CRA.runFrom_append (A : CRA α Q X) (q : Q) (x : X → ℝ) (u v : List α) :
    A.runFrom q x (u ++ v) =
      let cfg := A.runFrom q x u
      A.runFrom cfg.1 cfg.2 v := by
  induction u generalizing q x with
  | nil => simp
  | cons a u ih => simp only [List.cons_append, CRA.runFrom_cons, ih]

/-- A CRA has affine register updates if each `update q a` is `x ↦ M_{q,a} *ᵥ x + b_{q,a}`
(`main.tex:328`, `main.tex:438`). -/
def CRA.HasAffineUpdates [Fintype X] (A : CRA α Q X) : Prop :=
  ∃ (M : Q → α → Matrix X X ℝ) (b : Q → α → X → ℝ),
    ∀ q a x, A.update q a x = M q a *ᵥ x + b q a

theorem CRA.hasAffineUpdates_iff [Fintype X] {A : CRA α Q X} :
    A.HasAffineUpdates ↔
      ∃ (M : Q → α → Matrix X X ℝ) (b : Q → α → X → ℝ),
        ∀ q a x, A.update q a x = M q a *ᵥ x + b q a := Iff.rfl

/-- A CRA has linear register updates if each `update q a` is `x ↦ M_{q,a} *ᵥ x`
(`main.tex:433`). -/
def CRA.HasLinearUpdates [Fintype X] (A : CRA α Q X) : Prop :=
  ∃ (M : Q → α → Matrix X X ℝ), ∀ q a x, A.update q a x = M q a *ᵥ x

theorem CRA.hasLinearUpdates_iff [Fintype X] {A : CRA α Q X} :
    A.HasLinearUpdates ↔ ∃ (M : Q → α → Matrix X X ℝ), ∀ q a x, A.update q a x = M q a *ᵥ x :=
  Iff.rfl

/-- A CRA has an affine output function if each `output q` is `x ↦ c_q ⬝ᵥ x + d_q`
(`main.tex:449`, `main.tex:466`). -/
def CRA.HasAffineOutput [Fintype X] (A : CRA α Q X) : Prop :=
  ∃ (c : Q → X → ℝ) (d : Q → ℝ), ∀ q x, A.output q x = c q ⬝ᵥ x + d q

theorem CRA.hasAffineOutput_iff [Fintype X] {A : CRA α Q X} :
    A.HasAffineOutput ↔ ∃ (c : Q → X → ℝ) (d : Q → ℝ), ∀ q x, A.output q x = c q ⬝ᵥ x + d q :=
  Iff.rfl

/-- A CRA has a linear output function if each `output q` is `x ↦ c_q ⬝ᵥ x` (`main.tex:457`). -/
def CRA.HasLinearOutput [Fintype X] (A : CRA α Q X) : Prop :=
  ∃ (c : Q → X → ℝ), ∀ q x, A.output q x = c q ⬝ᵥ x

theorem CRA.hasLinearOutput_iff [Fintype X] {A : CRA α Q X} :
    A.HasLinearOutput ↔ ∃ (c : Q → X → ℝ), ∀ q x, A.output q x = c q ⬝ᵥ x := Iff.rfl

/-- An affine CRA has affine register updates and an affine output function. -/
def CRA.IsAffine [Fintype X] (A : CRA α Q X) : Prop :=
  A.HasAffineUpdates ∧ A.HasAffineOutput

theorem CRA.isAffine_iff [Fintype X] {A : CRA α Q X} :
    A.IsAffine ↔ A.HasAffineUpdates ∧ A.HasAffineOutput := Iff.rfl

/-- A linear CRA has linear register updates and a linear output function. -/
def CRA.IsLinear [Fintype X] (A : CRA α Q X) : Prop :=
  A.HasLinearUpdates ∧ A.HasLinearOutput

theorem CRA.isLinear_iff [Fintype X] {A : CRA α Q X} :
    A.IsLinear ↔ A.HasLinearUpdates ∧ A.HasLinearOutput := Iff.rfl

/-- A nonnegative affine CRA (over `ℝ≥0`, `main.tex:426-428`, `main.tex:466`). -/
def CRA.IsNonnegAffine [Fintype X] (A : CRA α Q X) : Prop :=
  (∀ i, 0 ≤ A.initVal i) ∧
  ∃ (M : Q → α → Matrix X X ℝ) (b : Q → α → X → ℝ) (c : Q → X → ℝ) (d : Q → ℝ),
    (∀ q a i j, 0 ≤ M q a i j) ∧ (∀ q a i, 0 ≤ b q a i) ∧
    (∀ q i, 0 ≤ c q i) ∧ (∀ q, 0 ≤ d q) ∧
    (∀ q a x, A.update q a x = M q a *ᵥ x + b q a) ∧
    (∀ q x, A.output q x = c q ⬝ᵥ x + d q)

theorem CRA.isNonnegAffine_iff [Fintype X] {A : CRA α Q X} :
    A.IsNonnegAffine ↔
      (∀ i, 0 ≤ A.initVal i) ∧
      ∃ (M : Q → α → Matrix X X ℝ) (b : Q → α → X → ℝ) (c : Q → X → ℝ) (d : Q → ℝ),
        (∀ q a i j, 0 ≤ M q a i j) ∧ (∀ q a i, 0 ≤ b q a i) ∧
        (∀ q i, 0 ≤ c q i) ∧ (∀ q, 0 ≤ d q) ∧
        (∀ q a x, A.update q a x = M q a *ᵥ x + b q a) ∧
        (∀ q x, A.output q x = c q ⬝ᵥ x + d q) := Iff.rfl

/-- A nonnegative linear CRA (over `ℝ≥0`, `main.tex:453`). -/
def CRA.IsNonnegLinear [Fintype X] (A : CRA α Q X) : Prop :=
  (∀ i, 0 ≤ A.initVal i) ∧
  ∃ (M : Q → α → Matrix X X ℝ) (c : Q → X → ℝ),
    (∀ q a i j, 0 ≤ M q a i j) ∧ (∀ q i, 0 ≤ c q i) ∧
    (∀ q a x, A.update q a x = M q a *ᵥ x) ∧
    (∀ q x, A.output q x = c q ⬝ᵥ x)

theorem CRA.isNonnegLinear_iff [Fintype X] {A : CRA α Q X} :
    A.IsNonnegLinear ↔
      (∀ i, 0 ≤ A.initVal i) ∧
      ∃ (M : Q → α → Matrix X X ℝ) (c : Q → X → ℝ),
        (∀ q a i j, 0 ≤ M q a i j) ∧ (∀ q i, 0 ≤ c q i) ∧
        (∀ q a x, A.update q a x = M q a *ᵥ x) ∧
        (∀ q x, A.output q x = c q ⬝ᵥ x) := Iff.rfl

/-- Syntax of Stochastic Regular Expressions (SREs) (`def:sre`, `main.tex:636-646`). -/
inductive SRE (α : Type*) where
  /-- Atomic Dirac distribution `δ_σ` on a single symbol `σ ∈ α`. -/
  | atom (σ : α) : SRE α
  /-- Convex combination `p r₁ + (1 - p) r₂` with `p ∈ (0, 1)`. -/
  | convex (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r₁ r₂ : SRE α) : SRE α
  /-- Cauchy product `r₁ · r₂`. -/
  | prod (r₁ r₂ : SRE α) : SRE α
  /-- Discounted Kleene star `r^*_p` with `p ∈ (0, 1)`. -/
  | star (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r : SRE α) : SRE α

/-- Quantitative language semantics `⟦r⟧` of a Stochastic Regular Expression (`main.tex:648-651`).
-/
noncomputable def SRE.semantics : SRE α → QuantLang α
  | .atom σ => dirac [σ]
  | .convex p _ r₁ r₂ => convexComb p r₁.semantics r₂.semantics
  | .prod r₁ r₂ => cauchyProd r₁.semantics r₂.semantics
  | .star p _ r => discountedStar p r.semantics

@[simp]
theorem SRE.semantics_atom (σ : α) : (SRE.atom σ).semantics = dirac [σ] := by
  rw [SRE.semantics]

@[simp]
theorem SRE.semantics_convex (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r₁ r₂ : SRE α) :
    (SRE.convex p hp r₁ r₂).semantics = convexComb p r₁.semantics r₂.semantics := by
  rw [SRE.semantics]

@[simp]
theorem SRE.semantics_prod (r₁ r₂ : SRE α) :
    (SRE.prod r₁ r₂).semantics = cauchyProd r₁.semantics r₂.semantics := by
  rw [SRE.semantics]

@[simp]
theorem SRE.semantics_star (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r : SRE α) :
    (SRE.star p hp r).semantics = discountedStar p r.semantics := by
  rw [SRE.semantics]

/-- Every SRE assigns weight `0` to the empty word `ε`. -/
theorem SRE.semantics_nil (r : SRE α) : r.semantics [] = 0 := by
  induction r with
  | atom σ =>
    rw [SRE.semantics_atom]
    exact dirac_of_ne (List.cons_ne_nil σ []).symm
  | convex p _ r₁ r₂ ih₁ ih₂ => simp [convexComb, ih₁, ih₂]
  | prod r₁ r₂ ih₁ ih₂ =>
    simp [cauchyProd, Cslib.Automata.Weighted.Series.mul, ih₁]
  | star p _ r _ =>
    rw [SRE.semantics_star]
    exact discountedStar_nil p r.semantics

/-- Every SRE defines a stochastic language (`main.tex:648-651`, `lemma: SRE-to-automata`). -/
theorem SRE.semantics_isStochastic (r : SRE α) : IsStochastic r.semantics := by
  induction r with
  | atom σ =>
    rw [SRE.semantics_atom]
    exact dirac_isStochastic [σ]
  | convex p hp r₁ r₂ ih₁ ih₂ =>
    rw [SRE.semantics_convex]
    exact convexComb_isStochastic ih₁ ih₂ ⟨hp.1.le, hp.2.le⟩
  | prod r₁ r₂ ih₁ ih₂ =>
    rw [SRE.semantics_prod]
    exact cauchyProd_isStochastic ih₁ ih₂
  | star p hp r ih =>
    rw [SRE.semantics_star]
    exact discountedStar_isStochastic hp ih r.semantics_nil

end AutomataAndSRE

end Papers.arxiv_2510_19276
