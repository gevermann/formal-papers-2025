module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Cyrusian, Nathan Kaplan,
   "Ordinarization numbers of numerical semigroups", arXiv:2506.10222 (v2),
   https://arxiv.org/abs/2506.10222, DOI: https://doi.org/10.1080/00927872.2026.2615092.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.Ordinarization
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2506_10222.Factorizations
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2506_10222.IntervalSemigroup

/-!
# Ordinarization Numbers of Supersymmetric Numerical Semigroups

This module formalizes symmetric and supersymmetric (strongly flat) numerical semigroups, their
Frobenius numbers, genera, minimal generators, Betti elements, factorization counts, nested
floor-minimum ordinarization sums, explicit `4`-generator invariants, and the `3`-generator
asymptotic ordinarization-to-genus ratio limit `1 / 6` (together with a counterexample to the
literal non-supersymmetric display) from Section 5 of Sogol Cyrusian and Nathan Kaplan,
*Ordinarization numbers of numerical semigroups* (`arXiv:2506.10222v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.10222».isSymmetricNumerical_iff_frobenius_mem_iff_notMem`,
  `Papers.«arxiv-2506.10222».isSymmetricNumerical_iff_two_mul_genus_eq_frobenius_add_one`.
- `Papers.«arxiv-2506.10222».supersymmetricGenerator`,
  `Papers.«arxiv-2506.10222».supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».IsSupersymmetricNumerical`,
  `Papers.«arxiv-2506.10222».isSupersymmetricNumerical_closure_pair`.
- `Papers.«arxiv-2506.10222».isNumericalSemigroup_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».minimalGenerators_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».embeddingDimension_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».numericalFrobenius_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».numericalFrobenius_supersymmetricSemigroup_int`,
  `Papers.«arxiv-2506.10222».isSymmetricNumerical_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».numericalGenus_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».two_mul_numericalGenus_supersymmetricSemigroup_int`,
  `Papers.«arxiv-2506.10222».numericalGenus_supersymmetricSemigroup_rat`.
- `Papers.«arxiv-2506.10222».ncard_tupleFactorizations_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».ncard_factorizations_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».multiFactorizationElements_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».smallestBettiElement_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».ncard_factorizations_supersymmetricSemigroup_of_lt`.
- `Papers.«arxiv-2506.10222».supersymmetricIteratedTailSum`,
  `Papers.«arxiv-2506.10222».supersymmetricOrdinarizationSum`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_supersymmetricSemigroup`,
  `Papers.«arxiv-2506.10222».supersymmetric_three_five_seven_eleven_invariants`.
- `Papers.«arxiv-2506.10222».TripleClosureLimitOneSixth`,
  `tendsto_ordinarizationNumber_div_genus_counterexample`, `not_tripleClosureLimitOneSixth`,
  `tendsto_ordinarizationNumber_div_genus_supersymmetric_three`,
  `tendsto_ordinarizationNumber_div_genus_supersymmetric_three_of_strictMono`.

## Source correspondence

Specification file: `arXiv:2506.10222`
`Cyrusian_Kaplan_Ordinarization_Numbers_of_Numerical_Semigroups_arXiv_v2.tex`.

- Definition 5.1 and genus characterization (lines 812–815):
  `isSymmetricNumerical_iff_frobenius_mem_iff_notMem`,
  `isSymmetricNumerical_iff_two_mul_genus_eq_frobenius_add_one`.
- Definition 5.2 and two-generator specialization (lines 817–820):
  `supersymmetricGenerator`, `supersymmetricSemigroup`, `IsSupersymmetricNumerical`,
  `isSupersymmetricNumerical_closure_pair`.
- `\label{Prop_genus_super}` and symmetry/Betti remarks (lines 823–832):
  `isNumericalSemigroup_supersymmetricSemigroup`, `minimalGenerators_supersymmetricSemigroup`,
  `embeddingDimension_supersymmetricSemigroup`, `numericalFrobenius_supersymmetricSemigroup`,
  `numericalFrobenius_supersymmetricSemigroup_int`, `isSymmetricNumerical_supersymmetricSemigroup`,
  `numericalGenus_supersymmetricSemigroup`, `two_mul_numericalGenus_supersymmetricSemigroup_int`,
  `numericalGenus_supersymmetricSemigroup_rat`,
  `multiFactorizationElements_supersymmetricSemigroup`,
  `smallestBettiElement_supersymmetricSemigroup`.
- Proposition 5.4 (lines 840–855): `TripleClosureLimitOneSixth`,
  `tendsto_ordinarizationNumber_div_genus_counterexample`, `not_tripleClosureLimitOneSixth`,
  `tendsto_ordinarizationNumber_div_genus_supersymmetric_three`,
  `tendsto_ordinarizationNumber_div_genus_supersymmetric_three_of_strictMono`.
- `\label{Prop_count_factorizations}` (lines 859–872):
  `ncard_tupleFactorizations_supersymmetricSemigroup`,
  `ncard_factorizations_supersymmetricSemigroup`.
- `\label{Theorem_ord_supersym}` (lines 877–900): `supersymmetricIteratedTailSum`,
  `supersymmetricOrdinarizationSum`, `ordinarizationNumber_supersymmetricSemigroup`.
- Example 5.7 (lines 903–914): `supersymmetric_three_five_seven_eleven_invariants`.
-/

public section
namespace Papers.arxiv_2506_10222
open AddSubmonoid

/-! ### Symmetric and supersymmetric numerical semigroups -/

/-- A numerical semigroup `S` is symmetric iff for all `x ≥ 0`, `x ∈ S ↔ F(S) - x ∉ S`. -/
theorem isSymmetricNumerical_iff_frobenius_mem_iff_notMem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.IsSymmetricNumerical ↔ ∀ x : ℤ, 0 ≤ x →
      (x ∈ (Nat.cast '' (S : Set ℕ) : Set ℤ) ↔
        S.numericalFrobenius - x ∉ (Nat.cast '' (S : Set ℕ) : Set ℤ)) := by
  have hF1 := numericalFrobenius_add_one S; by_cases htop : S = ⊤
  · subst htop; rw [numericalConductor_top] at hF1
    refine ⟨fun _ x hx ↦ ?_, fun _ ↦ isSymmetricNumerical_top⟩; rw [show
      (⊤ : AddSubmonoid ℕ).numericalFrobenius = -1 by omega]
    exact ⟨fun _ ⟨_, _, hm⟩ ↦ by omega, fun _ ↦ ⟨x.toNat, trivial, Int.toNat_of_nonneg hx⟩⟩
  · have := numericalConductor_pos hS htop; rw [isSymmetricNumerical_iff_forall_mem_iff_notMem hS]
    have hcast : ∀ n : ℕ, ((n : ℤ) ∈ (Nat.cast '' (S : Set ℕ) : Set ℤ)) ↔ n ∈ S := fun n ↦
      ⟨fun ⟨_, hmS, hmn⟩ ↦ (Nat.cast_injective hmn) ▸ hmS, fun hn ↦ ⟨n, hn, rfl⟩⟩
    refine ⟨fun hsym x hx ↦ ?_, fun hsym n hlt ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx; rw [hcast]
      by_cases hlt : n < S.numericalConductor
      · rw [show S.numericalFrobenius - (n : ℤ) = ((S.numericalConductor - 1 - n : ℕ) : ℤ) by omega,
          hcast]; exact hsym n hlt
      · exact ⟨fun _ ⟨_, _, hm⟩ ↦ by omega, fun _ ↦ mem_of_numericalConductor_le hS (by omega)⟩
    · have h := hsym (n : ℤ) (Nat.cast_nonneg n); rwa [hcast, show S.numericalFrobenius - (n : ℤ) =
        ((S.numericalConductor - 1 - n : ℕ) : ℤ) by omega, hcast] at h

/-- A numerical semigroup `S` is symmetric iff `2 * g(S) = F(S) + 1`. -/
theorem isSymmetricNumerical_iff_two_mul_genus_eq_frobenius_add_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔ 2 * (S.numericalGenus : ℤ) = S.numericalFrobenius + 1 := by
  have := numericalFrobenius_add_one S; rw [isSymmetricNumerical_iff]
  exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ ⟨hS, by omega⟩⟩

/-- The `i`-th supersymmetric generator `q_i = ∏_{j ≠ i} a_j` associated to `a : Fin n → ℕ`. -/
def supersymmetricGenerator {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, a j

theorem supersymmetricGenerator_def {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    supersymmetricGenerator a i = ∏ j ∈ Finset.univ.erase i, a j := by rfl

/-- Product identity `a_i * q_i = ∏ j, a_j`. -/
@[simp] theorem mul_supersymmetricGenerator {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    a i * supersymmetricGenerator a i = ∏ j : Fin n, a j := by
  rw [supersymmetricGenerator]; exact Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)

/-- The additive submonoid `⟨q_1, …, q_n⟩ ≤ ℕ` generated by `supersymmetricGenerator a`. -/
def supersymmetricSemigroup {n : ℕ} (a : Fin n → ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range (supersymmetricGenerator a))

theorem supersymmetricSemigroup_def {n : ℕ} (a : Fin n → ℕ) :
    supersymmetricSemigroup a = AddSubmonoid.closure (Set.range (supersymmetricGenerator a)) := by
  rfl

/-- Predicate expressing that `S` is a supersymmetric (strongly flat) numerical semigroup generated
by `q_i = (∏ j, a_j) / a_i` for strictly increasing pairwise coprime integers `2 ≤ a_1 < ⋯ < a_n`
with `n ≥ 2`. -/
def IsSupersymmetricNumerical (S : AddSubmonoid ℕ) : Prop :=
  ∃ n ≥ 2, ∃ a : Fin n → ℕ, StrictMono a ∧ (∀ i, 2 ≤ a i) ∧
    Pairwise (fun i j ↦ (a i).Coprime (a j)) ∧ S = supersymmetricSemigroup a

@[simp] theorem isSupersymmetricNumerical_iff {S : AddSubmonoid ℕ} :
    IsSupersymmetricNumerical S ↔
      ∃ n ≥ 2, ∃ a : Fin n → ℕ, StrictMono a ∧ (∀ i, 2 ≤ a i) ∧
        Pairwise (fun i j ↦ (a i).Coprime (a j)) ∧ S = supersymmetricSemigroup a := by rfl

/-- Every two-generator numerical semigroup `⟨a, b⟩` (`2 ≤ a < b`, `gcd(a, b) = 1`) is
supersymmetric. -/
theorem isSupersymmetricNumerical_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : a.Coprime b) : IsSupersymmetricNumerical (AddSubmonoid.closure ({a, b} : Set ℕ)) := by
  refine ⟨2, le_rfl, ![a, b], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> simp <;> omega, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j; exacts [absurd rfl hij, hcop, hcop.symm, absurd rfl hij]
  · rw [supersymmetricSemigroup]; congr 1; ext x; simp only [Set.mem_range, Fin.exists_fin_two,
      supersymmetricGenerator, Set.mem_insert_iff, Set.mem_singleton_iff,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide, show Finset.univ.erase (1 : Fin 2) = {0}
        by decide, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
local notation "sGen" => supersymmetricGenerator
local notation "sSemi" => supersymmetricSemigroup
local notation "PairCop" a => Pairwise (fun i j ↦ Nat.Coprime (a i) (a j))
private lemma sGen_pos {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (i : Fin n) : 0 < sGen a i :=
  Finset.prod_pos fun j _ ↦ by have := ha j; omega
private lemma prod_pos_of_two_le {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) : 0 < ∏ i, a i :=
  Finset.prod_pos fun i _ ↦ by have := ha i; omega
private lemma coprime_sGen {n : ℕ} {a : Fin n → ℕ} (hcop : PairCop a) (i : Fin n) :
    (a i).Coprime (sGen a i) :=
  Nat.Coprime.prod_right fun _ hj ↦ hcop (Finset.mem_erase.mp hj).1.symm
private lemma injective_sGen {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (hcop : PairCop a) :
    Function.Injective (sGen a) := fun i j hij ↦ by
  by_contra hne; have haij : a i = a j := Nat.eq_of_mul_eq_mul_right (sGen_pos ha i)
    (by rw [mul_supersymmetricGenerator a i, ← mul_supersymmetricGenerator a j, hij])
  have h1 := (hcop hne).gcd_eq_one; rw [← haij, Nat.gcd_self] at h1; have := ha i; omega
private lemma mem_sSemi_iff_tuple {n : ℕ} (a : Fin n → ℕ) (m : ℕ) :
    m ∈ sSemi a ↔ ∃ x : Fin n → ℕ, ∑ i : Fin n, x i * sGen a i = m := by
  rw [supersymmetricSemigroup]; refine ⟨fun hm ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · refine AddSubmonoid.closure_induction (fun _ ⟨i, hi⟩ ↦ ?_) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, by simp [add_mul, Finset.sum_add_distrib, hx, hy]⟩) hm
    refine ⟨Pi.single i 1, ?_⟩; subst hi; rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  · subst hx; refine AddSubmonoid.sum_mem _ fun i _ ↦ ?_
    induction x i with
    | zero => simp
    | succ _ ih =>
      rw [Nat.succ_mul]
      exact AddSubmonoid.add_mem _ ih (AddSubmonoid.subset_closure (Set.mem_range_self i))
private lemma int_dvd_sub_sum_mul_sGen {n : ℕ} (a : Fin n → ℕ) (z : Fin n → ℤ) (i : Fin n) :
    (a i : ℤ) ∣ (∑ j, z j * (sGen a j : ℤ)) - z i * (sGen a i : ℤ) := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  exact Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem a
    (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩))) (z j)
private lemma canonical_decomp_unique {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (hcop : PairCop a)
    {k₁ k₂ : ℤ} {r₁ r₂ : Fin n → ℕ} (hr₁ : ∀ i, r₁ i < a i) (hr₂ : ∀ i, r₂ i < a i)
    (heq : k₁ * (∏ i, (a i : ℤ)) + ∑ i, (r₁ i : ℤ) * (sGen a i : ℤ) =
      k₂ * (∏ i, (a i : ℤ)) + ∑ i, (r₂ i : ℤ) * (sGen a i : ℤ)) : k₁ = k₂ ∧ r₁ = r₂ := by
  have hr_fun : r₁ = r₂ := funext fun i ↦ by
    have hd1 := int_dvd_sub_sum_mul_sGen a (fun j ↦ (r₁ j : ℤ)) i
    have hd2 := int_dvd_sub_sum_mul_sGen a (fun j ↦ (r₂ j : ℤ)) i
    have hdA : (a i : ℤ) ∣ (k₂ - k₁) * (∏ j, (a j : ℤ)) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    obtain ⟨c, hc⟩ := (coprime_sGen hcop i).isCoprime.dvd_of_dvd_mul_right ((show
      ((r₁ i : ℤ) - r₂ i) * (sGen a i : ℤ) = (k₂ - k₁) * (∏ j, (a j : ℤ)) - ((∑ j, (r₁ j : ℤ) *
        sGen a j) - r₁ i * sGen a i) + ((∑ j, (r₂ j : ℤ) * sGen a j) - r₂ i * sGen a i) by linarith)
      ▸ dvd_add (dvd_sub hdA hd1) hd2)
    have := hr₁ i; have := hr₂ i; have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc; omega
  subst hr_fun; have hA_pos : (0 : ℤ) < ∏ i, (a i : ℤ) := by exact_mod_cast prod_pos_of_two_le ha
  exact ⟨mul_right_cancel₀ hA_pos.ne' (by linarith), rfl⟩
private lemma exists_canonical_decomp {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (hcop : PairCop a)
    (m : ℤ) : ∃ (k : ℤ) (r : Fin n → ℕ),
      (∀ i, r i < a i) ∧ m = k * (∏ i, (a i : ℤ)) + ∑ i, (r i : ℤ) * (sGen a i : ℤ) := by
  let r : Fin n → ℕ := fun i ↦ ((m * (sGen a i).gcdA (a i)) % (a i : ℤ)).toNat
  have hr_lt : ∀ i : Fin n, r i < a i := fun i ↦ by
    have hai : (0 : ℤ) < a i := by have := ha i; omega
    have := Int.emod_nonneg (m * (sGen a i).gcdA (a i)) hai.ne'
    have := Int.emod_lt_of_pos (m * (sGen a i).gcdA (a i)) hai; dsimp only [r]; omega
  have hdvd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (a i : ℤ) ∣ m - ∑ j, (r j : ℤ) * (sGen a j : ℤ) := fun i _ ↦ by
    have hai : (0 : ℤ) < a i := by have := ha i; omega
    have hr_c : (r i : ℤ) = (m * (sGen a i).gcdA (a i)) % (a i : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hai.ne')
    have hbez := Nat.gcd_eq_gcd_ab (sGen a i) (a i)
    rw [(coprime_sGen hcop i).symm.gcd_eq_one] at hbez
    push_cast at hbez; have hcong : (a i : ℤ) ∣ m - (r i : ℤ) * (sGen a i : ℤ) :=
      ⟨m * (sGen a i).gcdB (a i) + (sGen a i : ℤ) * ((m * (sGen a i).gcdA (a i)) / (a i : ℤ)), by
        rw [hr_c, Int.emod_def]; linear_combination m * hbez⟩
    exact (show m - ∑ j, (r j : ℤ) * sGen a j = (m - r i * sGen a i) -
      ((∑ j, (r j : ℤ) * sGen a j) - r i * sGen a i) by ring) ▸
        dvd_sub hcong (int_dvd_sub_sum_mul_sGen a (fun j ↦ r j) i)
  obtain ⟨k, hk⟩ := Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (hcop hij).isCoprime) hdvd
  exact ⟨k, r, hr_lt, by linarith⟩
private lemma tuple_canonical_decomp {n : ℕ} (a x : Fin n → ℕ) :
    (∑ i, x i * sGen a i : ℕ) = (∑ i, x i / a i) * (∏ i, a i) + ∑ i, (x i % a i) * sGen a i := by
  calc ∑ i, x i * sGen a i = ∑ i, ((x i / a i) * a i + x i % a i) * sGen a i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (x i / a i) (a i), Nat.div_add_mod]
    _ = (∑ i, x i / a i) * (∏ i, a i) + ∑ i, (x i % a i) * sGen a i := by
        simp [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
private lemma tuple_div_sum_and_mod_eq {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i)
    (hcop : PairCop a) {x y : Fin n → ℕ} (h : ∑ i, x i * sGen a i = ∑ i, y i * sGen a i) :
    ∑ i, x i / a i = ∑ i, y i / a i ∧ ∀ i, x i % a i = y i % a i := by
  have hcast : ((∑ i, x i / a i : ℕ) : ℤ) * (∏ i, (a i : ℤ)) +
      ∑ i, ((x i % a i : ℕ) : ℤ) * (sGen a i : ℤ) = ((∑ i, y i / a i : ℕ) : ℤ) * (∏ i, (a i : ℤ)) +
        ∑ i, ((y i % a i : ℕ) : ℤ) * (sGen a i : ℤ) := by
    exact_mod_cast (tuple_canonical_decomp a x).symm.trans (h.trans (tuple_canonical_decomp a y))
  obtain ⟨h1, h2⟩ := canonical_decomp_unique ha hcop (fun i ↦ Nat.mod_lt _ (by have := ha i; omega))
    (fun i ↦ Nat.mod_lt _ (by have := ha i; omega)) hcast
  exact ⟨Int.ofNat.inj h1, congr_fun h2⟩
private lemma mem_sSemi_iff_canonical {n : ℕ} {a : Fin n → ℕ} (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i)
    (hcop : PairCop a) {m : ℕ} {k : ℤ} {r : Fin n → ℕ} (hr : ∀ i, r i < a i)
    (hm : (m : ℤ) = k * (∏ i, (a i : ℤ)) + ∑ i, (r i : ℤ) * (sGen a i : ℤ)) :
    m ∈ sSemi a ↔ 0 ≤ k := by
  rw [mem_sSemi_iff_tuple]; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hk ↦ ?_⟩
  · subst hx; have hcast : ((∑ i, x i * sGen a i : ℕ) : ℤ) = ((∑ i, x i / a i : ℕ) : ℤ) *
        (∏ i, (a i : ℤ)) + ∑ i, ((x i % a i : ℕ) : ℤ) * (sGen a i : ℤ) := by
      exact_mod_cast tuple_canonical_decomp a x
    rw [(canonical_decomp_unique ha hcop hr (fun i ↦ Nat.mod_lt _ (by have := ha i; omega))
      (hm.symm.trans hcast)).1]; exact Nat.cast_nonneg _
  · obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk; let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨fun i ↦ r i + if i = i₀ then K * a i₀ else 0, Nat.cast_injective (R := ℤ) ?_⟩
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_assoc, mul_supersymmetricGenerator]; push_cast; linarith

/-! ### Frobenius number, genus, symmetry, and minimal generators -/

private lemma sSemi_eq_top_of_eq_one {n : ℕ} (a : Fin n → ℕ) (hn1 : n = 1) :
    sSemi a = ⊤ ∧ ∑ i, sGen a i = 1 := by
  subst hn1
  have h0 : sGen a 0 = 1 := by simp [supersymmetricGenerator]
  refine ⟨?_, by simp [h0]⟩
  ext m; simp only [AddSubmonoid.mem_top, iff_true]
  simpa [h0] using (sSemi a).nsmul_mem (AddSubmonoid.subset_closure ⟨0, rfl⟩) m
private lemma sum_sGen_lt_pred_mul_prod {n : ℕ} {a : Fin n → ℕ} (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i)
    (hcop : PairCop a) : ∑ i, sGen a i < (n - 1) * ∏ i, a i := by
  set A : ℕ := ∏ i, a i; have hA_pos : 0 < A := prod_pos_of_two_le ha
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hpair_lt : sGen a i₀ + sGen a i₁ < A := by
    have h23 : 3 ≤ a i₀ ∨ 3 ≤ a i₁ := by
      by_contra! h; have h1 : (a i₀).Coprime (a i₁) := hcop hij
      rw [show a i₀ = 2 by have := ha i₀; omega, show a i₁ = 2 by have := ha i₁; omega] at h1
      exact absurd h1 (by decide)
    have h0 : a i₀ * sGen a i₀ = A := mul_supersymmetricGenerator a i₀
    have h1 : a i₁ * sGen a i₁ = A := mul_supersymmetricGenerator a i₁
    have := ha i₀; have := ha i₁; rcases h23 with _ | _ <;> nlinarith
  have hrest_le : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, sGen a j ≤ (n - 2) * A := by
    refine (Finset.sum_le_sum (g := fun _ ↦ A) fun j _ ↦ ?_).trans ?_
    · have hj : a j * sGen a j = A := mul_supersymmetricGenerator a j
      rw [← hj]; exact Nat.le_mul_of_pos_left _ (by have := ha j; omega)
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨hij.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, smul_eq_mul, show n - 1 - 1 = n - 2 by omega]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase
    (Finset.univ.erase i₀) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₁⟩),
    show (n - 1) * A = A + (n - 2) * A by rw [show n - 1 = 1 + (n - 2) by omega]; ring]; omega
private lemma frobenius_nat_canonical_decomp {n : ℕ} {a : Fin n → ℕ} (hn : 2 ≤ n)
    (ha : ∀ i, 2 ≤ a i) (hcop : PairCop a) :
    (((n - 1) * (∏ i, a i) - ∑ i, sGen a i : ℕ) : ℤ) = (-1 : ℤ) * (∏ i, (a i : ℤ)) +
      ∑ i : Fin n, ((a i - 1 : ℕ) : ℤ) * (sGen a i : ℤ) := by
  rw [Nat.cast_sub (sum_sGen_lt_pred_mul_prod hn ha hcop).le]; push_cast
  have hpred : ∀ i : Fin n, ((a i - 1 : ℕ) : ℤ) * (sGen a i : ℤ) =
      (∏ j, (a j : ℤ)) - (sGen a i : ℤ) := fun i ↦ by
    rw [Nat.cast_sub (by have := ha i; omega)]; push_cast; linarith [show
      (a i : ℤ) * sGen a i = ∏ j, (a j : ℤ) from by exact_mod_cast mul_supersymmetricGenerator a i]
  simp_rw [hpred, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]; ring
private lemma mem_of_frobenius_nat_lt {n : ℕ} {a : Fin n → ℕ} (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i)
    (hcop : PairCop a) {m : ℕ} (hm : (n - 1) * (∏ i, a i) - ∑ i, sGen a i < m) : m ∈ sSemi a := by
  obtain ⟨k, r, hr, hm_decomp⟩ := exists_canonical_decomp ha hcop (m : ℤ)
  rw [mem_sSemi_iff_canonical hn ha hcop hr hm_decomp]
  have hF := frobenius_nat_canonical_decomp hn ha hcop
  have hr_le : ∑ i : Fin n, (r i : ℤ) * (sGen a i : ℤ) ≤ ∑ i : Fin n, ((a i - 1 : ℕ) : ℤ) *
      (sGen a i : ℤ) := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show r i ≤ a i - 1 by have := hr i; omega)) (Nat.cast_nonneg _)
  have hm_gt : (((n - 1) * (∏ i, a i) - ∑ i, sGen a i : ℕ) : ℤ) < m := by exact_mod_cast hm
  have hA_pos : (0 : ℤ) < ∏ i, (a i : ℤ) := by exact_mod_cast prod_pos_of_two_le ha
  by_contra hneg; have : k ≤ -1 := by omega
  nlinarith

/-- Every `supersymmetricSemigroup a` (`1 ≤ n`, `2 ≤ a_i` pairwise coprime) is numerical. -/
theorem isNumericalSemigroup_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    (supersymmetricSemigroup a).IsNumericalSemigroup := by
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [(sSemi_eq_top_of_eq_one a hn1.symm).1, ← ordinaryNumericalSemigroup_zero]
    exact isNumericalSemigroup_ordinaryNumericalSemigroup 0
  · exact (isNumericalSemigroup_iff_exists_bound _).mpr
      ⟨(n - 1) * (∏ i, a i) - (∑ i, sGen a i) + 1,
        fun _ hm ↦ mem_of_frobenius_nat_lt hn2 ha hcop (by omega)⟩

/-- Minimal generating set of `supersymmetricSemigroup a`. -/
@[simp] theorem minimalGenerators_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    (supersymmetricSemigroup a).minimalGenerators = Set.range (supersymmetricGenerator a) := by
  refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl) ?_
  rintro _ ⟨i, rfl⟩; rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨AddSubmonoid.subset_closure ⟨i, rfl⟩, sGen_pos ha i, fun u huS v hvS hup hvp huv ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (mem_sSemi_iff_tuple a u).mp huS
  obtain ⟨y, rfl⟩ := (mem_sSemi_iff_tuple a v).mp hvS
  by_cases hxi : 1 ≤ x i
  · have := (Nat.le_mul_of_pos_left _ hxi).trans (Finset.single_le_sum
      (f := fun l ↦ x l * sGen a l) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)); omega
  by_cases hyi : 1 ≤ y i
  · have := (Nat.le_mul_of_pos_left _ hyi).trans (Finset.single_le_sum
      (f := fun l ↦ y l * sGen a l) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)); omega
  have hdvd : a i ∣ sGen a i := by
    rw [huv, ← Finset.sum_add_distrib]; refine Finset.dvd_sum fun j _ ↦ ?_
    rw [← add_mul]; rcases eq_or_ne j i with rfl | hji
    · simp [show x j = 0 by omega, show y j = 0 by omega]
    · exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem a (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩)) _
  have := Nat.le_of_dvd zero_lt_one ((coprime_sGen hcop i).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have := ha i; omega

/-- The embedding dimension of `supersymmetricSemigroup a` is `n`. -/
@[simp] theorem embeddingDimension_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    embeddingDimension (supersymmetricSemigroup a) = n := by
  rw [embeddingDimension_def, minimalGenerators_supersymmetricSemigroup ha hcop,
    Set.ncard_range_of_injective (injective_sGen ha hcop), Nat.card_fin]

/-- Frobenius number of `supersymmetricSemigroup a` for `2 ≤ n` and pairwise coprime `a_i ≥ 2`. -/
theorem numericalFrobenius_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    ∑ i, supersymmetricGenerator a i < (n - 1) * (∏ i, a i) ∧
      (supersymmetricSemigroup a).numericalFrobenius =
        ((n - 1 : ℕ) : ℤ) * (∏ i, (a i : ℤ)) - ∑ i, (supersymmetricGenerator a i : ℤ) := by
  have hlt := sum_sGen_lt_pred_mul_prod hn ha hcop; refine ⟨hlt, ?_⟩
  rw [show ((n - 1 : ℕ) : ℤ) * (∏ i, (a i : ℤ)) - ∑ i, (sGen a i : ℤ) =
    (((n - 1) * (∏ i, a i) - ∑ i, sGen a i : ℕ) : ℤ) by rw [Nat.cast_sub hlt.le]; push_cast; rfl,
    numericalFrobenius_eq_natCast_iff]
  refine ⟨?_, fun _ hm ↦ mem_of_frobenius_nat_lt hn ha hcop hm⟩
  rw [mem_sSemi_iff_canonical hn ha hcop (fun i ↦ by have := ha i; omega)
    (frobenius_nat_canonical_decomp hn ha hcop)]; omega

/-- Integer Frobenius-number formula `F(S) = (n - 1) ∏ a_i - ∑ q_i` valid for all `1 ≤ n`. -/
theorem numericalFrobenius_supersymmetricSemigroup_int {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    (supersymmetricSemigroup a).numericalFrobenius =
      ((n : ℤ) - 1) * (∏ i, (a i : ℤ)) - ∑ i, (supersymmetricGenerator a i : ℤ) := by
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · obtain ⟨htop, hsum⟩ := sSemi_eq_top_of_eq_one a hn1.symm
    have hsum_z : ∑ i, (sGen a i : ℤ) = 1 := by exact_mod_cast hsum
    rw [htop, numericalFrobenius_top, hsum_z]; subst hn1; ring
  · rw [(numericalFrobenius_supersymmetricSemigroup hn2 ha hcop).2, Nat.cast_sub hn]; simp

private lemma numericalConductor_sSemi {n : ℕ} {a : Fin n → ℕ} (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i)
    (hcop : PairCop a) :
    (sSemi a).numericalConductor = (n - 1) * (∏ i, a i) - (∑ i, sGen a i) + 1 := by
  obtain ⟨hlt, hF⟩ := numericalFrobenius_supersymmetricSemigroup hn ha hcop
  have := numericalFrobenius_add_one (sSemi a)
  have hcast : (((n - 1) * (∏ i, a i) - (∑ i, sGen a i) : ℕ) : ℤ) =
      ((n - 1 : ℕ) : ℤ) * (∏ i, (a i : ℤ)) - ∑ i, (sGen a i : ℤ) := by
    rw [Nat.cast_sub hlt.le]; push_cast; rfl
  rw [← hcast] at hF; omega

/-- Every `supersymmetricSemigroup a` (`1 ≤ n`, `2 ≤ a_i` pairwise coprime) is symmetric. -/
theorem isSymmetricNumerical_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    (supersymmetricSemigroup a).IsSymmetricNumerical := by
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [(sSemi_eq_top_of_eq_one a hn1.symm).1]; exact isSymmetricNumerical_top
  · rw [isSymmetricNumerical_iff_forall_mem_iff_notMem
      (isNumericalSemigroup_supersymmetricSemigroup hn ha hcop)]
    have hc := numericalConductor_sSemi hn2 ha hcop
    set F_nat : ℕ := (n - 1) * (∏ i, a i) - ∑ i, sGen a i
    have hF_decomp := frobenius_nat_canonical_decomp hn2 ha hcop
    intro m hm_lt; rw [show (sSemi a).numericalConductor - 1 = F_nat by omega]
    obtain ⟨k, r, hr, hm_decomp⟩ := exists_canonical_decomp ha hcop (m : ℤ)
    let r' : Fin n → ℕ := fun i ↦ a i - 1 - r i
    have hr' : ∀ i : Fin n, r' i < a i := fun i ↦ by dsimp only [r']; have := ha i; omega
    have hsub : ((F_nat - m : ℕ) : ℤ) = (-1 - k) * (∏ i, (a i : ℤ)) +
        ∑ i : Fin n, (r' i : ℤ) * (sGen a i : ℤ) := by
      rw [Nat.cast_sub (by omega : m ≤ F_nat), hF_decomp, hm_decomp]
      have hr'_c : ∀ i : Fin n, (r' i : ℤ) * (sGen a i : ℤ) =
          ((a i - 1 : ℕ) : ℤ) * sGen a i - r i * sGen a i :=
        fun i ↦ by dsimp only [r']; rw [Nat.cast_sub (by have := hr i; omega)]; ring
      simp_rw [hr'_c, Finset.sum_sub_distrib]; ring
    rw [mem_sSemi_iff_canonical hn2 ha hcop hr hm_decomp,
      mem_sSemi_iff_canonical hn2 ha hcop hr' hsub]; omega

/-- Genus formula in `ℕ` for `supersymmetricSemigroup a` when `2 ≤ n` and `a_i ≥ 2` are pairwise
coprime. -/
theorem numericalGenus_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    2 ∣ ((n - 1) * (∏ i, a i) - (∑ i, supersymmetricGenerator a i) + 1) ∧
      2 * (supersymmetricSemigroup a).numericalGenus =
        (n - 1) * (∏ i, a i) - (∑ i, supersymmetricGenerator a i) + 1 ∧
      (supersymmetricSemigroup a).numericalGenus =
        ((n - 1) * (∏ i, a i) - (∑ i, supersymmetricGenerator a i) + 1) / 2 := by
  have hsym := (isSymmetricNumerical_iff _).mp
    (isSymmetricNumerical_supersymmetricSemigroup (by omega) ha hcop)
  have hc := numericalConductor_sSemi hn ha hcop
  have h2g : 2 * (sSemi a).numericalGenus = (n - 1) * (∏ i, a i) - (∑ i, sGen a i) + 1 := by omega
  exact ⟨⟨(sSemi a).numericalGenus, h2g.symm⟩, h2g, by omega⟩

/-- Integer genus identity `2 * g(S) = 1 + (n - 1) ∏ a_i - ∑ q_i` valid for all `1 ≤ n`. -/
theorem two_mul_numericalGenus_supersymmetricSemigroup_int {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    2 * ((supersymmetricSemigroup a).numericalGenus : ℤ) =
      1 + ((n : ℤ) - 1) * (∏ i, (a i : ℤ)) - ∑ i, (supersymmetricGenerator a i : ℤ) := by
  have hsym := (isSymmetricNumerical_iff_two_mul_genus_eq_frobenius_add_one
    (isNumericalSemigroup_supersymmetricSemigroup hn ha hcop)).mp
      (isSymmetricNumerical_supersymmetricSemigroup hn ha hcop)
  rw [numericalFrobenius_supersymmetricSemigroup_int hn ha hcop] at hsym; linarith

/-- Rational genus formula `(g(S) : ℚ) = (1 + (n - 1) ∏ a_i - ∑ q_i) / 2` valid for all `1 ≤ n`. -/
theorem numericalGenus_supersymmetricSemigroup_rat {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    ((supersymmetricSemigroup a).numericalGenus : ℚ) =
      (1 + ((n : ℚ) - 1) * (∏ i, (a i : ℚ)) - ∑ i, (supersymmetricGenerator a i : ℚ)) / 2 := by
  have h := congrArg (Int.cast (R := ℚ))
    (two_mul_numericalGenus_supersymmetricSemigroup_int hn ha hcop)
  push_cast at h; linarith

/-! ### Factorization counts, Betti elements, and ordinarization sums -/

/-- Auxiliary tail nested sum over `b_2, …, b_n` with coordinate upper bounds `a_i - 1`. -/
def supersymmetricIteratedTailSum : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, _, _ => 1
  | _ + 1, q, a, rem => ∑ b ∈ Finset.Iic (min (rem / q 0) (a 0 - 1)),
      supersymmetricIteratedTailSum (Fin.tail q) (Fin.tail a) (rem - b * q 0)

/-- Nested floor-minimum sum counting elements of `supersymmetricSemigroup a` up to `N`. -/
def supersymmetricOrdinarizationSum : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, a, N => ∑ b₁ ∈ Finset.Iic (N / supersymmetricGenerator a 0),
      supersymmetricIteratedTailSum (Fin.tail (supersymmetricGenerator a)) (Fin.tail a)
        (N - b₁ * supersymmetricGenerator a 0)

private def tailBoundedFinset : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → ℕ) → ℕ → Finset (Fin k → ℕ)
  | 0, _, _, _ => {Fin.elim0}
  | k + 1, q, a, rem => (Finset.Iic (min (rem / q 0) (a 0 - 1))).biUnion fun b ↦
      (tailBoundedFinset (Fin.tail q) (Fin.tail a) (rem - b * q 0)).image
        (@Fin.cons k (fun _ ↦ ℕ) b)
private lemma mem_tailBoundedFinset : ∀ {k : ℕ} {q a : Fin k → ℕ}, (∀ j, 0 < q j) →
    (∀ j, 1 ≤ a j) → ∀ {rem : ℕ} {b : Fin k → ℕ},
    b ∈ tailBoundedFinset q a rem ↔ (∀ j, b j < a j) ∧ ∑ j, b j * q j ≤ rem
  | 0, _, _, _, _, _, b => by simp [tailBoundedFinset, Subsingleton.elim b Fin.elim0]
  | k + 1, q, a, hq, ha, rem, b => by
    simp only [tailBoundedFinset, Finset.mem_biUnion, Finset.mem_Iic, le_min_iff,
      Nat.le_div_iff_mul_le (hq 0), Finset.mem_image]; have ha0 := ha 0
    refine ⟨fun ⟨b₀, ⟨_, _⟩, u, hu, hEq⟩ ↦ ?_, fun ⟨hlt, hsum⟩ ↦ ⟨b 0,
      ⟨by rw [Fin.sum_univ_succ] at hsum; omega, by have := hlt 0; omega⟩, Fin.tail b, ?_,
      Fin.cons_self_tail b⟩⟩
    · subst hEq; obtain ⟨hu1, hu2⟩ := (mem_tailBoundedFinset (q := Fin.tail q) (a := Fin.tail a)
        (fun j ↦ hq j.succ) (fun j ↦ ha j.succ)).mp hu
      refine ⟨fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; omega)
        (fun j ↦ by simp only [Fin.cons_succ]; exact hu1 j) i, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      change b₀ * q 0 + ∑ j : Fin k, u j * Fin.tail q j ≤ rem; omega
    · rw [mem_tailBoundedFinset (q := Fin.tail q) (a := Fin.tail a) (fun j ↦ hq j.succ)
        (fun j ↦ ha j.succ)]; rw [Fin.sum_univ_succ] at hsum
      change b 0 * q 0 + ∑ j : Fin k, Fin.tail b j * Fin.tail q j ≤ rem at hsum
      exact ⟨fun j ↦ hlt j.succ, by omega⟩
private lemma card_tailBoundedFinset : ∀ {k : ℕ} (q a : Fin k → ℕ) (rem : ℕ),
    (tailBoundedFinset q a rem).card = supersymmetricIteratedTailSum q a rem
  | 0, _, _, _ => by simp [tailBoundedFinset, supersymmetricIteratedTailSum]
  | k + 1, q, a, rem => by
    rw [tailBoundedFinset, supersymmetricIteratedTailSum,
      Finset.card_biUnion fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_]
    · have hinj : ∀ b : ℕ, Function.Injective (@Fin.cons k (fun _ ↦ ℕ) b) :=
        fun _ _ _ h ↦ by simpa only [Fin.tail_cons] using congrArg Fin.tail h
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.card_image_of_injective _ (hinj b), card_tailBoundedFinset]
    · simp only [Finset.mem_image] at hw₁ hw₂; obtain ⟨_, _, rfl⟩ := hw₁; obtain ⟨_, _, hEq⟩ := hw₂
      exact hne (by simpa only [Fin.cons_zero] using (congr_fun hEq 0).symm)
private lemma sum_range_add_choose (m : ℕ) :
    ∀ K : ℕ, ∑ j ∈ Finset.range (K + 1), (j + m).choose m = (K + m + 1).choose (m + 1)
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_range_succ, sum_range_add_choose m K,
      show K + 1 + m = K + m + 1 by omega, Nat.choose_succ_succ (K + m + 1) m, add_comm]
private lemma iteratedTailSum_ones : ∀ (d K M : ℕ), K < M →
    supersymmetricIteratedTailSum (fun _ : Fin d ↦ 1) (fun _ : Fin d ↦ M) K = (K + d).choose d
  | 0, _, _, _ => by simp [supersymmetricIteratedTailSum]
  | d + 1, K, M, hKM => by
    rw [supersymmetricIteratedTailSum, show min (K / 1) (M - 1) = K by omega,
      show Finset.Iic K = Finset.range (K + 1) by ext j; simp]
    have hcongr : ∑ b ∈ Finset.range (K + 1), supersymmetricIteratedTailSum
        (Fin.tail fun _ : Fin (d + 1) ↦ 1) (Fin.tail fun _ : Fin (d + 1) ↦ M) (K - b * 1) =
        ∑ b ∈ Finset.range (K + 1), (K - b + d).choose d := Finset.sum_congr rfl fun b hb ↦ by
      rw [Finset.mem_range] at hb; rw [mul_one]; exact iteratedTailSum_ones d (K - b) M (by omega)
    have hrefl := Finset.sum_range_reflect (fun j ↦ (j + d).choose d) (K + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hcongr, hrefl, sum_range_add_choose d K, show K + (d + 1) = K + d + 1 by omega]

/-- Binomial formula `choose(n + ∑ ⌊x_i / a_i⌋ - 1, n - 1)` for the number of tuple factorizations
of `m` in `supersymmetricGenerator a` (`1 ≤ n`, `a_i ≥ 2` pairwise coprime). -/
theorem ncard_tupleFactorizations_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j))
    {m : ℕ} {x : Fin n → ℕ} (hx : x ∈ tupleFactorizations (supersymmetricGenerator a) m) :
    (tupleFactorizations (supersymmetricGenerator a) m).ncard =
      (n + (∑ i, x i / a i) - 1).choose (n - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [mem_tupleFactorizations_iff] at hx; set K : ℕ := ∑ i, x i / a i
  let r : Fin (d + 1) → ℕ := fun i ↦ x i % a i
  have hr_lt : ∀ i, r i < a i := fun i ↦ Nat.mod_lt _ (by have := ha i; omega)
  have hx_decomp : m = K * (∏ i, a i) + ∑ i, r i * sGen a i :=
    hx.symm.trans (tuple_canonical_decomp a x)
  have hy_eq : ∀ y ∈ tupleFactorizations (sGen a) m, ∑ i, y i / a i = K ∧ ∀ i, y i % a i = r i :=
    fun y hy ↦ tuple_div_sum_and_mod_eq ha hcop ((mem_tupleFactorizations_iff.mp hy).trans hx.symm)
  let F := tailBoundedFinset (fun _ : Fin d ↦ 1) (fun _ : Fin d ↦ K + 1) K
  have hmem_F : ∀ u : Fin d → ℕ, u ∈ F ↔ ∑ j, u j ≤ K := fun u ↦ by
    rw [mem_tailBoundedFinset (fun _ ↦ zero_lt_one) (fun _ ↦ Nat.le_add_left 1 K)]
    simp only [mul_one]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h), h⟩⟩
  rw [show d + 1 + K - 1 = K + d by omega, Nat.add_sub_cancel,
    ← iteratedTailSum_ones d K (K + 1) (Nat.lt_succ_self K), ← card_tailBoundedFinset,
    ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun y _ j ↦ y j.succ / a j.succ) (fun y hy ↦ ?_)
    (fun y₁ y₂ hy₁ hy₂ hdiv ↦ funext fun i ↦ ?_) (fun u hu ↦ ?_)
  · rw [Finset.mem_coe, hmem_F]; have hK := (hy_eq y hy).1; rw [Fin.sum_univ_succ] at hK
    exact (Nat.le_add_left _ _).trans hK.le
  · have h1 := (hy_eq y₁ hy₁).1; have h2 := (hy_eq y₂ hy₂).1; rw [Fin.sum_univ_succ] at h1 h2
    have hsum_succ : ∑ j : Fin d, y₁ j.succ / a j.succ = ∑ j : Fin d, y₂ j.succ / a j.succ :=
      Finset.sum_congr rfl fun j _ ↦ congr_fun hdiv j
    have hdiv_all : y₁ i / a i = y₂ i / a i := Fin.cases (by omega) (fun j ↦ congr_fun hdiv j) i
    rw [← Nat.div_add_mod (y₁ i) (a i), ← Nat.div_add_mod (y₂ i) (a i), hdiv_all,
      (hy_eq y₁ hy₁).2 i, (hy_eq y₂ hy₂).2 i]
  · have huK := (hmem_F u).mp (Finset.mem_coe.mp hu)
    let w : Fin (d + 1) → ℕ := Fin.cons (K - ∑ j, u j) u
    have hw_sum : ∑ i, w i = K := by
      dsimp only [w]; simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega
    refine ⟨fun i ↦ w i * a i + r i, ?_, funext fun j ↦ ?_⟩
    · rw [mem_tupleFactorizations_iff, hx_decomp, ← hw_sum]
      simp [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    · dsimp only [w]; rw [Fin.cons_succ, mul_comm (u j) (a j.succ),
        Nat.mul_add_div (by have := ha j.succ; omega), Nat.div_eq_of_lt (hr_lt j.succ), add_zero]

/-- Binomial formula `choose(n + ∑ ⌊x_i / a_i⌋ - 1, n - 1)` for `|(factorizations S m)|` when
`S = supersymmetricSemigroup a` (`1 ≤ n`, `a_i ≥ 2` pairwise coprime) and `x` is any tuple
factorization of `m`. -/
theorem ncard_factorizations_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j))
    {m : ℕ} {x : Fin n → ℕ} (hx : x ∈ tupleFactorizations (supersymmetricGenerator a) m) :
    (factorizations (supersymmetricSemigroup a) m).ncard =
      (n + (∑ i, x i / a i) - 1).choose (n - 1) := by
  rw [ncard_factorizations_eq_tupleFactorizations (injective_sGen ha hcop)
    (minimalGenerators_supersymmetricSemigroup ha hcop).symm m]
  exact ncard_tupleFactorizations_supersymmetricSemigroup hn ha hcop hx

/-- For `2 ≤ n` and pairwise coprime `a_i ≥ 2`, the set of elements of `supersymmetricSemigroup a`
admitting more than one factorization is `{(∏ i, a_i) + s | s ∈ supersymmetricSemigroup a}`. -/
theorem multiFactorizationElements_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    multiFactorizationElements (supersymmetricSemigroup a) =
      (fun s ↦ (∏ i, a i) + s) '' (supersymmetricSemigroup a : Set ℕ) := by
  have hn1 : 1 ≤ n := by omega
  ext m; simp only [mem_multiFactorizationElements_iff, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨hmS, hgt1⟩; obtain ⟨x, hx_sum⟩ := (mem_sSemi_iff_tuple a m).mp hmS
    rw [ncard_factorizations_supersymmetricSemigroup hn1 ha hcop
      (mem_tupleFactorizations_iff.mpr hx_sum)] at hgt1
    have hK_ne : ∑ i, x i / a i ≠ 0 := fun h0 ↦ by rw [h0, add_zero, Nat.choose_self] at hgt1; omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK_ne
    have haj : a j ≤ x j := by
      have := (Nat.le_div_iff_mul_le (by have := ha j; omega)).mp (Nat.pos_of_ne_zero hj); omega
    refine ⟨∑ i, (if i = j then x j - a j else x i) * sGen a i,
      (mem_sSemi_iff_tuple a _).mpr ⟨_, rfl⟩, ?_⟩
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      show (if i = j then x j - a j else x i) * sGen a i + (if i = j then a j * sGen a j else 0) =
          x i * sGen a i by
        rcases eq_or_ne i j with rfl | hij
        · simp only [↓reduceIte, ← add_mul, Nat.sub_add_cancel haj]
        · simp [hij]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j] at hsum
    simp only [Finset.mem_univ, ↓reduceIte, mul_supersymmetricGenerator] at hsum; omega
  · rintro ⟨s, hsS, rfl⟩; obtain ⟨y, hy_sum⟩ := (mem_sSemi_iff_tuple a s).mp hsS
    let i₀ : Fin n := ⟨0, by omega⟩; let x : Fin n → ℕ := fun i ↦ y i + if i = i₀ then a i₀ else 0
    have hx_sum : ∑ i, x i * sGen a i = (∏ i, a i) + s := by
      simp only [x, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_supersymmetricGenerator, hy_sum, add_comm]
    refine ⟨(mem_sSemi_iff_tuple a _).mpr ⟨x, hx_sum⟩, ?_⟩
    rw [ncard_factorizations_supersymmetricSemigroup hn1 ha hcop
      (mem_tupleFactorizations_iff.mpr hx_sum)]
    have hK_ge1 : 1 ≤ ∑ i, x i / a i := (show 1 ≤ x i₀ / a i₀ by
      dsimp only [x]; simp only [↓reduceIte]
      exact Nat.div_pos (Nat.le_add_left _ _) (by have := ha i₀; omega)).trans (Finset.single_le_sum
        (f := fun i ↦ x i / a i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hle := Nat.choose_le_choose (n - 1) (show (n - 1) + 1 ≤ n + (∑ i, x i / a i) - 1 by omega)
    rw [Nat.choose_symm_add, Nat.choose_one_right] at hle; omega

/-- For `2 ≤ n` and pairwise coprime `a_i ≥ 2`, `smallestBettiElement (supersymmetricSemigroup a) =
∏ i, a_i`. -/
@[simp] theorem smallestBettiElement_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    smallestBettiElement (supersymmetricSemigroup a) = ∏ i, a i := by
  have hS := isNumericalSemigroup_supersymmetricSemigroup (by omega) ha hcop
  have hmem := smallestBettiElement_mem hS fun htop ↦ by
    have hc := numericalConductor_sSemi hn ha hcop; rw [htop, numericalConductor_top] at hc; omega
  have hle := smallestBettiElement_le (S := sSemi a) (b := ∏ i, a i) (by
    rw [multiFactorizationElements_supersymmetricSemigroup hn ha hcop]
    exact ⟨0, (sSemi a).zero_mem, by simp⟩)
  rw [multiFactorizationElements_supersymmetricSemigroup hn ha hcop] at hmem
  obtain ⟨_, _, hs⟩ := hmem; dsimp only at hs; omega

/-- Every `m ∈ supersymmetricSemigroup a` with `m < ∏ i, a_i` has a unique factorization. -/
theorem ncard_factorizations_supersymmetricSemigroup_of_lt {n : ℕ} {a : Fin n → ℕ}
    (hn : 2 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j))
    {m : ℕ} (hm : m ∈ supersymmetricSemigroup a) (hlt : m < ∏ i, a i) :
    (factorizations (supersymmetricSemigroup a) m).ncard = 1 :=
  ncard_factorizations_eq_one_of_mem_of_lt_smallestBetti hm
    (by rwa [smallestBettiElement_supersymmetricSemigroup hn ha hcop])

private lemma supersymmetricOrdinarizationSum_eq_ncard {n : ℕ} {a : Fin n → ℕ} (hn : 1 ≤ n)
    (ha : ∀ i, 2 ≤ a i) (hcop : PairCop a) (N : ℕ) :
    supersymmetricOrdinarizationSum a N = ((sSemi a : Set ℕ) ∩ Set.Iic N).ncard := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let q := sGen a; have hq_pos : ∀ i, 0 < q i := sGen_pos ha
  let a' : Fin (k + 1) → ℕ := Fin.cons (N / q 0 + 1) (Fin.tail a)
  have ha' : ∀ i, 1 ≤ a' i := fun i ↦ Fin.cases (by simp [a'])
    (fun j ↦ by simp only [a', Fin.cons_succ, Fin.tail]; have := ha j.succ; omega) i
  have hmem_S : ∀ b : Fin (k + 1) → ℕ,
      b ∈ tailBoundedFinset q a' N ↔ (∀ i, i ≠ 0 → b i < a i) ∧ ∑ i, b i * q i ≤ N := fun b ↦ by
    rw [mem_tailBoundedFinset hq_pos ha']
    refine ⟨fun ⟨hlt, hsum⟩ ↦ ⟨fun i hi ↦ ?_, hsum⟩, fun ⟨hlt, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩⟩
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi; simpa [a', Fin.tail] using hlt j.succ
    · refine Fin.cases ?_ (fun j ↦ by simpa [a', Fin.tail] using hlt j.succ (Fin.succ_ne_zero j)) i
      have hb0 : b 0 ≤ N / q 0 := (Nat.le_div_iff_mul_le (hq_pos 0)).mpr ((Finset.single_le_sum
        (f := fun j ↦ b j * q j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hsum)
      simp only [a', Fin.cons_zero]; omega
  rw [show supersymmetricOrdinarizationSum a N = (tailBoundedFinset q a' N).card by
    rw [card_tailBoundedFinset, supersymmetricOrdinarizationSum, supersymmetricIteratedTailSum]
    simp [a', q], ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun b _ ↦ ∑ i, b i * q i)
    (fun b hb ↦ ⟨(mem_sSemi_iff_tuple a _).mpr ⟨b, rfl⟩, ((hmem_S b).mp (Finset.mem_coe.mp hb)).2⟩)
    (fun b₁ b₂ hb₁ hb₂ hsum_eq ↦ ?_) (fun m ⟨hmS, hm_le⟩ ↦ ?_)
  · have hb₁' := (hmem_S b₁).mp (Finset.mem_coe.mp hb₁)
    have hb₂' := (hmem_S b₂).mp (Finset.mem_coe.mp hb₂)
    obtain ⟨hdiv_sum, hmod_eq⟩ := tuple_div_sum_and_mod_eq ha hcop hsum_eq
    have hdiv0 : ∀ b : Fin (k + 1) → ℕ, (∀ i, i ≠ 0 → b i < a i) → ∑ i, b i / a i = b 0 / a 0 :=
      fun b hb ↦ Finset.sum_eq_single 0 (fun i _ hi ↦ Nat.div_eq_of_lt (hb i hi))
        (fun h0 ↦ absurd (Finset.mem_univ 0) h0)
    rw [hdiv0 b₁ hb₁'.1, hdiv0 b₂ hb₂'.1] at hdiv_sum
    ext i; rw [← Nat.div_add_mod (b₁ i) (a i), ← Nat.div_add_mod (b₂ i) (a i), hmod_eq i]
    rcases eq_or_ne i 0 with rfl | hi; · rw [hdiv_sum]
    · rw [Nat.div_eq_of_lt (hb₁'.1 i hi), Nat.div_eq_of_lt (hb₂'.1 i hi)]
  · obtain ⟨x, rfl⟩ := (mem_sSemi_iff_tuple a m).mp hmS
    let b : Fin (k + 1) → ℕ := fun i ↦ (x i % a i) + if i = 0 then (∑ j, x j / a j) * a 0 else 0
    have hb_sum : ∑ i, b i * q i = ∑ i, x i * q i := by
      simp only [b, q, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_assoc, mul_supersymmetricGenerator]
      rw [add_comm, ← tuple_canonical_decomp]
    refine ⟨b, Finset.mem_coe.mpr ((hmem_S b).mpr ⟨fun i hi ↦ ?_, hb_sum.symm ▸ hm_le⟩), hb_sum⟩
    simp only [b, hi, ↓reduceIte, add_zero]; exact Nat.mod_lt _ (by have := ha i; omega)

/-- Exact nested floor-minimum sum formula `r(S) = supersymmetricOrdinarizationSum a (g(S)) - 1`
for `S = supersymmetricSemigroup a` (`1 ≤ n`, `a_i ≥ 2` pairwise coprime). -/
theorem ordinarizationNumber_supersymmetricSemigroup {n : ℕ} {a : Fin n → ℕ}
    (hn : 1 ≤ n) (ha : ∀ i, 2 ≤ a i) (hcop : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    let S := supersymmetricSemigroup a
    1 ≤ supersymmetricOrdinarizationSum a S.numericalGenus ∧
      S.ordinarizationNumber = supersymmetricOrdinarizationSum a S.numericalGenus - 1 := by
  dsimp only; rw [ordinarizationNumber_eq_ncard
    (isNumericalSemigroup_supersymmetricSemigroup hn ha hcop),
    supersymmetricOrdinarizationSum_eq_ncard hn ha hcop]
  have hpart : ((sSemi a : Set ℕ) ∩ Set.Iic (sSemi a).numericalGenus) =
      insert 0 ((sSemi a : Set ℕ) ∩ Set.Icc 1 (sSemi a).numericalGenus) := by
    ext m; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iic, Set.mem_insert_iff,
      Set.mem_Icc]; exact ⟨fun ⟨hmS, hle⟩ ↦ (eq_or_ne m 0).elim Or.inl fun _ ↦ Or.inr
        ⟨hmS, by omega, hle⟩, fun h ↦ h.elim (fun h0 ↦ h0 ▸ ⟨(sSemi a).zero_mem, Nat.zero_le _⟩)
          fun ⟨hmS, _, hle⟩ ↦ ⟨hmS, hle⟩⟩
  rw [hpart, Set.ncard_insert_of_notMem (by simp)
    ((Set.finite_Icc 1 _).subset Set.inter_subset_right)]; omega

/-- Explicit invariants `S = ⟨105, 165, 231, 385⟩`, `g(S) = 1290`, and `r(S) = 228` for the
supersymmetric numerical semigroup associated to `(3, 5, 7, 11)`. Both the direct nested sum
(`![3, 5, 7, 11]`) and the reordered generator display `(105, 165, 231, 385)` (`![11, 7, 5, 3]`)
evaluate to `228`. -/
theorem supersymmetric_three_five_seven_eleven_invariants :
    let S := supersymmetricSemigroup ![3, 5, 7, 11]
    S = AddSubmonoid.closure ({105, 165, 231, 385} : Set ℕ) ∧ S.numericalGenus = 1290 ∧
      S.ordinarizationNumber = 228 ∧
      supersymmetricOrdinarizationSum ![3, 5, 7, 11] 1290 - 1 = 228 ∧
      supersymmetricOrdinarizationSum ![11, 7, 5, 3] 1290 - 1 = 228 := by
  dsimp only; have hS_eq : sSemi ![3, 5, 7, 11] =
      AddSubmonoid.closure ({105, 165, 231, 385} : Set ℕ) := by
    rw [supersymmetricSemigroup]; congr 1; ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
  have ha : ∀ i : Fin 4, 2 ≤ ![3, 5, 7, 11] i := by decide
  have hcop : Pairwise fun i j : Fin 4 ↦ (![3, 5, 7, 11] i).Coprime (![3, 5, 7, 11] j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hg : (sSemi ![3, 5, 7, 11]).numericalGenus = 1290 := by
    rw [(numericalGenus_supersymmetricSemigroup (by decide : 2 ≤ 4) ha hcop).2.2]; decide
  have hr : (sSemi ![3, 5, 7, 11]).ordinarizationNumber = 228 := by
    rw [(ordinarizationNumber_supersymmetricSemigroup (by decide : 1 ≤ 4) ha hcop).2, hg]; decide
  exact ⟨hS_eq, hg, hr, by decide, by decide⟩

/-! ### Three-generator asymptotic ratio limit `1 / 6` and non-supersymmetric counterexample -/

/-- Predicate asserting that for every sequence of pairwise coprime triples `2 ≤ a_i < b_i < c_i`
with `StrictMono a`, the non-supersymmetric closure `⟨a_i, b_i, c_i⟩` has ordinarization-to-genus
ratio converging to `1 / 6`. -/
def TripleClosureLimitOneSixth : Prop :=
  ∀ a b c : ℕ → ℕ, (∀ i, 2 ≤ a i ∧ a i < b i ∧ b i < c i) →
    (∀ i, (a i).Coprime (b i) ∧ (a i).Coprime (c i) ∧ (b i).Coprime (c i)) → StrictMono a →
    Filter.Tendsto (fun i ↦
      ((AddSubmonoid.closure ({a i, b i, c i} : Set ℕ)).ordinarizationNumber : ℝ) /
        ((AddSubmonoid.closure ({a i, b i, c i} : Set ℕ)).numericalGenus : ℝ))
      Filter.atTop (nhds (1 / 6 : ℝ))

@[simp] theorem tripleClosureLimitOneSixth_iff :
    TripleClosureLimitOneSixth ↔
      ∀ a b c : ℕ → ℕ, (∀ i, 2 ≤ a i ∧ a i < b i ∧ b i < c i) →
        (∀ i, (a i).Coprime (b i) ∧ (a i).Coprime (c i) ∧ (b i).Coprime (c i)) → StrictMono a →
        Filter.Tendsto (fun i ↦
          ((AddSubmonoid.closure ({a i, b i, c i} : Set ℕ)).ordinarizationNumber : ℝ) /
            ((AddSubmonoid.closure ({a i, b i, c i} : Set ℕ)).numericalGenus : ℝ))
          Filter.atTop (nhds (1 / 6 : ℝ)) := by rfl

/-- For the pairwise coprime triples `(4i + 3, 4i + 4, 4i + 5)`, the semigroups
`S_i = ⟨4i + 3, 4i + 4, 4i + 5⟩` satisfy `r(S_i) / g(S_i) → 1 / 4`. -/
theorem tendsto_ordinarizationNumber_div_genus_counterexample :
    Filter.Tendsto (fun i : ℕ ↦
      ((AddSubmonoid.closure ({4 * i + 3, 4 * i + 4, 4 * i + 5} : Set ℕ)).ordinarizationNumber : ℝ)
        / ((AddSubmonoid.closure ({4 * i + 3, 4 * i + 4, 4 * i + 5} : Set ℕ)).numericalGenus : ℝ))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have hS_eq : ∀ i : ℕ, AddSubmonoid.closure ({4 * i + 3, 4 * i + 4, 4 * i + 5} : Set ℕ) =
      intervalSemigroup (4 * i + 3) 2 := fun i ↦ by
    rw [intervalSemigroup_def]; congr 1; ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]; omega
  simp_rw [hS_eq]; have hinv : Filter.Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hlim : Filter.Tendsto (fun i : ℕ ↦ (1 + 2 * (i : ℝ)⁻¹) /
      ((2 + (i : ℝ)⁻¹) * (2 + 2 * (i : ℝ)⁻¹))) Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (2 : ℝ))).div
      (((tendsto_const_nhds (x := (2 : ℝ))).add hinv).mul
        ((tendsto_const_nhds (x := (2 : ℝ))).add (hinv.const_mul (2 : ℝ)))) (by norm_num)
    rw [show (1 / 4 : ℝ) = (1 + 2 * (0 : ℝ)) / ((2 + 0) * (2 + 2 * 0)) by norm_num]; exact h
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩)
  have ha : 1 ≤ 4 * i + 3 := by omega
  have hx : 1 ≤ 2 := by omega
  have hxa : 2 < 4 * i + 3 - 1 := by omega
  have hceil : ⌈(((4 * i + 3 : ℕ) : ℚ) - 1) / (2 : ℕ)⌉₊ = 2 * i + 1 := by
    rw [natCeil_sub_one_div_eq ha hx]; omega
  have hg := (numericalGenus_intervalSemigroup ha hx hxa.le).2.2
  have hr := (ordinarizationNumber_intervalSemigroup_of_odd ha hx hxa (hceil ▸ ⟨i, rfl⟩)).2
  rw [hceil, show (2 * i + 1) * (2 * i + 1 - 1) / 2 = (2 * i + 1) * i by
    rw [Nat.add_sub_cancel, show (2 * i + 1) * (2 * i) = ((2 * i + 1) * i) * 2 by ring]
    omega] at hg
  rw [hceil] at hr; obtain ⟨d, hd⟩ := (Nat.even_mul_succ_self i).two_dvd
  have hsq : (2 * i + 1) ^ 2 - 1 = 8 * d := by
    have : (2 * i + 1) ^ 2 = 4 * (i * (i + 1)) + 1 := by ring
    omega
  rw [hsq, Nat.add_sub_cancel, Nat.mul_div_right i (by decide : 0 < 2)] at hr
  have : (2 * i + 1) * (4 * i + 3) =
      (2 * i + 1) * (2 * i + 2) + (2 * i + 1) * i * 2 + (2 * i + 1) := by ring
  have : d * 2 + i = i * (i + 2) := by nlinarith
  dsimp only; rw [show (intervalSemigroup (4 * i + 3) 2).ordinarizationNumber = i * (i + 2) by
    omega, show (intervalSemigroup (4 * i + 3) 2).numericalGenus = (2 * i + 1) * (2 * i + 2) by
      omega]
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hi_ne]

/-- Negation of `TripleClosureLimitOneSixth`, witnessed by `(4i + 3, 4i + 4, 4i + 5)`. -/
theorem not_tripleClosureLimitOneSixth : ¬ TripleClosureLimitOneSixth := fun hclaim ↦ by
  have h16 := hclaim (fun i ↦ 4 * i + 3) (fun i ↦ 4 * i + 4) (fun i ↦ 4 * i + 5)
    (fun _ ↦ ⟨by omega, by omega, by omega⟩)
    (fun i ↦ ⟨by rw [show 4 * i + 4 = (4 * i + 3) + 1 by omega, Nat.coprime_self_add_right]
                 exact Nat.coprime_one_right _,
      by rw [show 4 * i + 5 = (4 * i + 3) + 2 by omega, Nat.coprime_self_add_right]
         exact (Nat.coprime_two_left.mpr ⟨2 * i + 1, by omega⟩).symm,
      by rw [show 4 * i + 5 = (4 * i + 4) + 1 by omega, Nat.coprime_self_add_right]
         exact Nat.coprime_one_right _⟩) (fun _ _ hij ↦ by dsimp only; omega)
  have heq := tendsto_nhds_unique tendsto_ordinarizationNumber_div_genus_counterexample h16
  norm_num at heq
private lemma sGen_three (a b c : ℕ) : sGen ![a, b, c] = ![b * c, a * c, a * b] := by
  ext i; fin_cases i <;> simp [supersymmetricGenerator,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
private lemma pairwise_coprime_three {a b c : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) : PairCop ![a, b, c] :=
  fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hab, hac, hab.symm, absurd rfl hij, hbc, hac.symm, hbc.symm,
      absurd rfl hij]
private lemma numericalGenus_sSemi_three_lt {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    (sSemi ![a, b, c]).numericalGenus < a * b * c := by
  have ha3 : ∀ i : Fin 3, 2 ≤ ![a, b, c] i := fun i ↦ by fin_cases i <;> simp <;> omega
  have h2g := (numericalGenus_supersymmetricSemigroup (by decide : 2 ≤ 3) ha3
    (pairwise_coprime_three hab hac hbc)).2.1
  rw [sGen_three] at h2g; simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h2g
  have : 1 < b * c + a * c + a * b := by nlinarith
  have : 0 < a * b * c := by positivity
  omega
private lemma sum_step_div {q m : ℕ} (hq : 0 < q) (hge : q ≤ m) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (m / q + 1), f (m - k * q) =
      f m + ∑ k ∈ Finset.range ((m - q) / q + 1), f (m - q - k * q) := by
  rw [Nat.div_eq_sub_div hq hge, Finset.sum_range_succ' _ ((m - q) / q + 1), Nat.zero_mul,
    Nat.sub_zero, add_comm]; exact congrArg (f m + ·) (Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.sub_sub, show (k + 1) * q = q + k * q by ring])
private lemma sum_three_volume_sandwich {q₀ q₁ q₂ N : ℕ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    let C : ℕ := ∑ x ∈ Finset.range (N / q₀ + 1),
      ∑ y ∈ Finset.range ((N - x * q₀) / q₁ + 1), ((N - x * q₀ - y * q₁) / q₂ + 1)
    N ^ 3 ≤ 6 * q₀ * q₁ * q₂ * C ∧ 6 * q₀ * q₁ * q₂ * C ≤ (N + q₀ + q₁ + q₂) ^ 3 := by
  let S₂ : ℕ → ℕ := fun m ↦ ∑ y ∈ Finset.range (m / q₁ + 1), ((m - y * q₁) / q₂ + 1)
  have h1d : ∀ m : ℕ, m ≤ q₂ * (m / q₂ + 1) ∧ q₂ * (m / q₂ + 1) ≤ m + q₂ := fun m ↦ by
    have := Nat.div_add_mod m q₂; have := Nat.mod_lt m hq₂
    have : q₂ * (m / q₂ + 1) = q₂ * (m / q₂) + q₂ := by ring
    exact ⟨by omega, by omega⟩
  have h2d : ∀ m : ℕ, m ^ 2 ≤ 2 * q₁ * q₂ * S₂ m ∧ 2 * q₁ * q₂ * S₂ m ≤ (m + q₁ + q₂) ^ 2 := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    obtain ⟨h1, h2⟩ := h1d m; by_cases hge : q₁ ≤ m
    · have hstep : S₂ m = (m / q₂ + 1) + S₂ (m - q₁) := sum_step_div hq₁ hge (fun z ↦ z / q₂ + 1)
      obtain ⟨ih1, ih2⟩ := ih (m - q₁) (Nat.sub_lt (by omega) hq₁)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + q₁ := ⟨m - q₁, by omega⟩
      rw [Nat.add_sub_cancel] at hstep ih1 ih2; rw [hstep, mul_add, mul_assoc (2 * q₁) q₂]
      have := Nat.mul_le_mul_left (2 * q₁) h1; have := Nat.mul_le_mul_left (2 * q₁) h2
      have : 2 * q₁ * (m' + q₁) + m' ^ 2 = (m' + q₁) ^ 2 + q₁ ^ 2 := by ring
      have : (m' + q₁ + q₁ + q₂) ^ 2 =
          (m' + q₁ + q₂) ^ 2 + 2 * q₁ * (m' + q₁ + q₂) + q₁ ^ 2 := by ring
      exact ⟨by omega, by omega⟩
    · rw [show S₂ m = m / q₂ + 1 by simp [S₂, Nat.div_eq_of_lt (by omega : m < q₁)],
        mul_assoc (2 * q₁) q₂]; have : m ^ 2 ≤ q₁ * m := by
        rw [sq]; exact Nat.mul_le_mul_right m (by omega)
      have := Nat.mul_le_mul_left (2 * q₁) h1; have := Nat.mul_le_mul_left (2 * q₁) h2
      have : 2 * q₁ * m = q₁ * m + q₁ * m := by ring
      have : (m + q₁ + q₂) ^ 2 = (m + q₂) ^ 2 + 2 * q₁ * (m + q₂) + q₁ ^ 2 := by ring
      exact ⟨by omega, by omega⟩
  let S₃ : ℕ → ℕ := fun M ↦ ∑ x ∈ Finset.range (M / q₀ + 1), S₂ (M - x * q₀)
  suffices ∀ M : ℕ, M ^ 3 ≤ 6 * q₀ * q₁ * q₂ * S₃ M ∧
      6 * q₀ * q₁ * q₂ * S₃ M ≤ (M + q₀ + q₁ + q₂) ^ 3 from this N
  intro M; induction M using Nat.strong_induction_on with | ind M ih =>
  obtain ⟨h1, h2⟩ := h2d M
  have h6 : ∀ k, 6 * q₀ * q₁ * q₂ * k = 3 * q₀ * (2 * q₁ * q₂ * k) := fun _ ↦ by ring
  by_cases hge : q₀ ≤ M
  · have hstep : S₃ M = S₂ M + S₃ (M - q₀) := sum_step_div hq₀ hge S₂
    obtain ⟨ih1, ih2⟩ := ih (M - q₀) (Nat.sub_lt (by omega) hq₀)
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + q₀ := ⟨M - q₀, by omega⟩
    rw [Nat.add_sub_cancel] at hstep ih1 ih2; rw [hstep, mul_add, h6 (S₂ (M' + q₀))]
    have := Nat.mul_le_mul_left (3 * q₀) h1; have := Nat.mul_le_mul_left (3 * q₀) h2
    have : 3 * q₀ * (M' + q₀) ^ 2 + M' ^ 3 = (M' + q₀) ^ 3 + 3 * M' * q₀ ^ 2 + 2 * q₀ ^ 3 := by ring
    have : (M' + q₀ + q₀ + q₁ + q₂) ^ 3 = (M' + q₀ + q₁ + q₂) ^ 3 +
        3 * q₀ * (M' + q₀ + q₁ + q₂) ^ 2 + 3 * q₀ ^ 2 * (M' + q₀ + q₁ + q₂) + q₀ ^ 3 := by ring
    exact ⟨by omega, by omega⟩
  · rw [show S₃ M = S₂ M by simp [S₃, Nat.div_eq_of_lt (by omega : M < q₀)], h6]
    have : M ^ 3 ≤ q₀ * M ^ 2 := by
      rw [show M ^ 3 = M * M ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_le_mul_left (3 * q₀) h1; have := Nat.mul_le_mul_left (3 * q₀) h2
    have : 3 * q₀ * M ^ 2 = q₀ * M ^ 2 + 2 * (q₀ * M ^ 2) := by ring
    have : (M + q₀ + q₁ + q₂) ^ 3 = (M + q₁ + q₂) ^ 3 +
        3 * q₀ * (M + q₁ + q₂) ^ 2 + 3 * q₀ ^ 2 * (M + q₁ + q₂) + q₀ ^ 3 := by ring
    exact ⟨by omega, by omega⟩
private lemma supersymmetricOrdinarizationSum_three_eq_sum {a b c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    let g := (sSemi ![a, b, c]).numericalGenus
    supersymmetricOrdinarizationSum ![a, b, c] g = ∑ x ∈ Finset.range (g / (b * c) + 1),
      ∑ y ∈ Finset.range ((g - x * (b * c)) / (a * c) + 1),
        ((g - x * (b * c) - y * (a * c)) / (a * b) + 1) := by
  dsimp only; set g := (sSemi ![a, b, c]).numericalGenus
  have hg_lt : g < a * b * c := numericalGenus_sSemi_three_lt ha hb hc hab hac hbc
  have hIic : ∀ M : ℕ, Finset.Iic M = Finset.range (M + 1) := fun M ↦ by ext k; simp
  have ht3 : ∀ u v w : ℕ, Fin.tail ![u, v, w] = ![v, w] := fun _ _ _ ↦ by ext i; fin_cases i <;> rfl
  have ht2 : ∀ u v : ℕ, Fin.tail ![u, v] = ![v] := fun _ _ ↦ by ext i; fin_cases i; rfl
  rw [supersymmetricOrdinarizationSum, sGen_three, ht3, ht3, Matrix.cons_val_zero, hIic]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hlt1 : (g - x * (b * c)) / (a * c) < b := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (lt_of_le_of_lt (Nat.sub_le _ _) (by linarith))
  rw [supersymmetricIteratedTailSum, ht2, ht2, Matrix.cons_val_zero, Matrix.cons_val_zero,
    min_eq_left (by omega), hIic]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hlt2 : (g - x * (b * c) - y * (a * c)) / (a * b) < c := (Nat.div_lt_iff_lt_mul
    (by positivity)).mpr (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le _ _)
      (by linarith)))
  rw [supersymmetricIteratedTailSum, Matrix.cons_val_zero, Matrix.cons_val_zero,
    min_eq_left (by omega), hIic]; simp [supersymmetricIteratedTailSum]
/-- For pairwise coprime triples `2 ≤ a_i < b_i < c_i` with `a_i → ∞`, the supersymmetric
semigroups `S_i = supersymmetricSemigroup ![a_i, b_i, c_i] = ⟨b_i c_i, a_i c_i, a_i b_i⟩` satisfy
`r(S_i) / g(S_i) → 1 / 6`. -/
theorem tendsto_ordinarizationNumber_div_genus_supersymmetric_three
    {a b c : ℕ → ℕ} (hord : ∀ i, 2 ≤ a i ∧ a i < b i ∧ b i < c i)
    (hcop : ∀ i, (a i).Coprime (b i) ∧ (a i).Coprime (c i) ∧ (b i).Coprime (c i))
    (ha_tendsto : Filter.Tendsto a Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i ↦
      ((supersymmetricSemigroup ![a i, b i, c i]).ordinarizationNumber : ℝ) /
        ((supersymmetricSemigroup ![a i, b i, c i]).numericalGenus : ℝ))
      Filter.atTop (nhds (1 / 6 : ℝ)) := by
  let S : ℕ → AddSubmonoid ℕ := fun i ↦ sSemi ![a i, b i, c i]
  let A : ℕ → ℝ := fun i ↦ (a i : ℝ) * b i * c i
  let Q : ℕ → ℝ := fun i ↦ (b i : ℝ) * c i + (a i : ℝ) * c i + (a i : ℝ) * b i
  let gR : ℕ → ℝ := fun i ↦ ((S i).numericalGenus : ℝ)
  have hA_pos : ∀ i, 0 < A i := fun i ↦ by
    obtain ⟨_, _, _⟩ := hord i
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      (Nat.cast_pos.mpr (by omega))
  have hinv : ∀ f : ℕ → ℕ, (∀ i, a i ≤ f i) →
      Filter.Tendsto (fun i ↦ ((f i : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) := fun f hf ↦
    tendsto_inv_atTop_nhds_zero_nat.comp (Filter.tendsto_atTop_mono hf ha_tendsto)
  have hainv := hinv a fun _ ↦ le_rfl; have hbinv := hinv b fun i ↦ (hord i).2.1.le
  have hcinv := hinv c fun i ↦ ((hord i).2.1.trans (hord i).2.2).le
  have hg_info : ∀ i, 0 < gR i ∧ 2 * gR i = 2 * A i - Q i + 1 := fun i ↦ by
    obtain ⟨_, _, _⟩ := hord i; obtain ⟨hcab, hcac, hcbc⟩ := hcop i
    have ha3 : ∀ j : Fin 3, 2 ≤ ![a i, b i, c i] j := fun j ↦ by fin_cases j <;> simp <;> omega
    have hcop3 := pairwise_coprime_three hcab hcac hcbc
    have hlt := (numericalFrobenius_supersymmetricSemigroup (by decide : 2 ≤ 3) ha3 hcop3).1
    have h2g := (numericalGenus_supersymmetricSemigroup (by decide : 2 ≤ 3) ha3 hcop3).2.1
    have hg_pos : 0 < gR i := Nat.cast_pos.mpr (by dsimp [S]; omega)
    have hcast : ((2 * (S i).numericalGenus : ℕ) : ℝ) = (((3 - 1) * (∏ j, ![a i, b i, c i] j) -
        (∑ j, sGen ![a i, b i, c i] j) + 1 : ℕ) : ℝ) := congrArg Nat.cast h2g
    rw [Nat.cast_add, Nat.cast_sub hlt.le, sGen_three] at hcast
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hcast; push_cast at hcast; dsimp only [gR, A, Q]
    exact ⟨hg_pos, by linarith⟩
  have hQA_tendsto : Filter.Tendsto (fun i ↦ Q i / A i) Filter.atTop (nhds (0 : ℝ)) := by
    refine (show Filter.Tendsto (fun i ↦ ((a i : ℝ))⁻¹ + ((b i : ℝ))⁻¹ + ((c i : ℝ))⁻¹)
      Filter.atTop (nhds (0 : ℝ)) by simpa using (hainv.add hbinv).add hcinv).congr fun i ↦ ?_
    obtain ⟨_, _, _⟩ := hord i; have ha0 : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : (c i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp only [Q, A]; field_simp
  have hinvA_tendsto : Filter.Tendsto (fun i ↦ (A i)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    (show Filter.Tendsto (fun i ↦ ((a i : ℝ))⁻¹ * ((b i : ℝ))⁻¹ * ((c i : ℝ))⁻¹) Filter.atTop
      (nhds (0 : ℝ)) by simpa using (hainv.mul hbinv).mul hcinv).congr fun i ↦ by dsimp [A]; ring
  have hgA_tendsto : Filter.Tendsto (fun i ↦ gR i / A i) Filter.atTop (nhds (1 : ℝ)) := by
    rw [show (fun i ↦ gR i / A i) = fun i ↦ 1 - (1 / 2 : ℝ) * (Q i / A i) + (1 / 2 : ℝ) * (A i)⁻¹
      from by ext i; have := (hA_pos i).ne'; have := (hg_info i).2; field_simp; linarith]
    simpa using (tendsto_const_nhds.sub (hQA_tendsto.const_mul (1 / 2 : ℝ))).add
      (hinvA_tendsto.const_mul (1 / 2 : ℝ))
  have hsand_i : ∀ i, gR i ^ 3 ≤ 6 * A i ^ 2 * (((S i).ordinarizationNumber : ℝ) + 1) ∧
      6 * A i ^ 2 * (((S i).ordinarizationNumber : ℝ) + 1) ≤ (gR i + Q i) ^ 3 := fun i ↦ by
    obtain ⟨ha2, _, _⟩ := hord i; obtain ⟨hcab, hcac, hcbc⟩ := hcop i
    have ha3 : ∀ j : Fin 3, 2 ≤ ![a i, b i, c i] j := fun j ↦ by fin_cases j <;> simp <;> omega
    obtain ⟨h1, hr_eq⟩ := ordinarizationNumber_supersymmetricSemigroup (by decide : 1 ≤ 3) ha3
      (pairwise_coprime_three hcab hcac hcbc)
    have hsum_eq := supersymmetricOrdinarizationSum_three_eq_sum ha2 (by omega) (by omega)
      hcab hcac hcbc
    have hsand := sum_three_volume_sandwich (q₀ := b i * c i) (q₁ := a i * c i) (q₂ := a i * b i)
      (N := (S i).numericalGenus) (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
    dsimp only [S] at h1 hr_eq hsum_eq hsand ⊢; rw [← hsum_eq, show
      supersymmetricOrdinarizationSum ![a i, b i, c i] (sSemi ![a i, b i, c i]).numericalGenus =
        (sSemi ![a i, b i, c i]).ordinarizationNumber + 1 by omega] at hsand
    have h1_r := Nat.cast_le (α := ℝ).mpr hsand.1; have h2_r := Nat.cast_le (α := ℝ).mpr hsand.2
    push_cast at h1_r h2_r; dsimp only [gR, S, A, Q]; exact ⟨by linarith, by linarith⟩
  have hlo_lim : Filter.Tendsto (fun i ↦ ((gR i / A i) ^ 3 - 6 * (A i)⁻¹) / (6 * (gR i / A i)))
      Filter.atTop (nhds (1 / 6 : ℝ)) := by
    have h := ((hgA_tendsto.pow 3).sub (hinvA_tendsto.const_mul 6)).div
      (hgA_tendsto.const_mul 6) (by norm_num)
    rwa [show ((1 : ℝ) ^ 3 - 6 * 0) / (6 * 1) = 1 / 6 by norm_num] at h
  have hhi_lim : Filter.Tendsto (fun i ↦ (gR i / A i + Q i / A i) ^ 3 / (6 * (gR i / A i)))
      Filter.atTop (nhds (1 / 6 : ℝ)) := by
    have h := ((hgA_tendsto.add hQA_tendsto).pow 3).div (hgA_tendsto.const_mul 6) (by norm_num)
    rwa [show ((1 : ℝ) + 0) ^ 3 / (6 * 1) = 1 / 6 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (Filter.Eventually.of_forall fun i ↦ ?_) (Filter.Eventually.of_forall fun i ↦ ?_)
  · have hA_pos_i := hA_pos i; have hg_pos := (hg_info i).1
    have hs1 := (hsand_i i).1; dsimp only [S] at hs1 ⊢
    rw [le_div_iff₀ hg_pos, show ((gR i / A i) ^ 3 - 6 * (A i)⁻¹) / (6 * (gR i / A i)) * gR i =
      (gR i ^ 3 - 6 * A i ^ 2) / (6 * A i ^ 2) by field_simp [hA_pos_i.ne', hg_pos.ne'],
      div_le_iff₀ (by positivity)]; nlinarith
  · have hA_pos_i := hA_pos i; have hg_pos := (hg_info i).1
    have hs2 := (hsand_i i).2; dsimp only [S] at hs2 ⊢
    rw [div_le_iff₀ hg_pos, show (gR i / A i + Q i / A i) ^ 3 / (6 * (gR i / A i)) * gR i =
      (gR i + Q i) ^ 3 / (6 * A i ^ 2) by field_simp [hA_pos_i.ne', hg_pos.ne'],
      le_div_iff₀ (by positivity)]; nlinarith

/-- For pairwise coprime triples `2 ≤ a_i < b_i < c_i` with `StrictMono a`, the supersymmetric
semigroups `S_i = supersymmetricSemigroup ![a_i, b_i, c_i]` satisfy `r(S_i) / g(S_i) → 1 / 6`. -/
theorem tendsto_ordinarizationNumber_div_genus_supersymmetric_three_of_strictMono
    {a b c : ℕ → ℕ} (hord : ∀ i, 2 ≤ a i ∧ a i < b i ∧ b i < c i)
    (hcop : ∀ i, (a i).Coprime (b i) ∧ (a i).Coprime (c i) ∧ (b i).Coprime (c i))
    (ha_mono : StrictMono a) :
    Filter.Tendsto (fun i ↦
      ((supersymmetricSemigroup ![a i, b i, c i]).ordinarizationNumber : ℝ) /
        ((supersymmetricSemigroup ![a i, b i, c i]).numericalGenus : ℝ))
      Filter.atTop (nhds (1 / 6 : ℝ)) :=
  tendsto_ordinarizationNumber_div_genus_supersymmetric_three hord hcop ha_mono.tendsto_atTop

end Papers.arxiv_2506_10222
