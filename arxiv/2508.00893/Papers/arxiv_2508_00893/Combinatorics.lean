module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2508_00893.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
# Combinatorial Walk Counts, SBM/GBM Fourier Modes, and Spectral Non-Degeneracy

## Source correspondence
- `main.tex:1444-1543` (`\label{combinat}`, Appendix Theorem A.1): `cyclicBlockPatterns`,
  `card_cyclicBlockPatterns_*`, `sum_card_cyclicBlockPatterns_real`.
- `main.tex:501-555`:
  `two_mul_pow_sub_card_circularPerm_le`, `pow_sub_card_circularPerm_le_real`,
  `card_circularPerm_agreeCount_eq_sum`, `card_circularPerm_agreeCount_error_bound`.
- `main.tex:444-447, 1550-1570` (`\label{append_sbm}`, Lemma A.2): `realFourierCoeff_const`,
  `sbm_satisfies_conditions`.
- `main.tex:1572-1596` (`\label{new_condition_gbm}`, Lemma A.3): `realFourierCoeff_gbmKernel`,
  `expectedDensity_gbmKernel`, `errata_lemmaA3_*`, `gbm_bad_params_measure_zero`.

## Formalization Notes
In `arXiv:2508.00893v1`, `main.tex:543, 554` writes `|S(\alpha)| = p` for agreements instead of
disagreements (`|S(\alpha)| = m - p`); `main.tex:1552` prints product limit `k` instead of `d`;
`main.tex:1572-1596` omits `r_in, r_out < 1 / 2` and condition `(25)` from `\mathcal{B}`.
-/

public section
namespace Papers.arxiv_2508_00893
open MeasureTheory UnitAddTorus
open scoped ENNReal Matrix Topology

/-! ### Cyclic block disagreement counts -/

/-- Cyclic consecutive disagreement indicator `x i != x ((i + 1) mod m)` on `Fin m`. -/
def disagreeTuple {m k : ℕ} (x : Fin m → Fin k) : Fin m → Bool :=
  fun i ↦ x i != x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩
theorem disagreeTuple_def {m k : ℕ} (x : Fin m → Fin k) :
    disagreeTuple x = fun i ↦ x i != x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := by rfl
@[simp] theorem disagreeTuple_apply {m k : ℕ} (x : Fin m → Fin k) (i : Fin m) :
    disagreeTuple x i = (x i != x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩) := by rfl
theorem disagreeTuple_apply_of_neZero {m k : ℕ} [NeZero m] (x : Fin m → Fin k) (i : Fin m) :
    disagreeTuple x i = (x i != x (i + 1)) := by
  rw [disagreeTuple_apply]; congr 2; ext
  rcases m with _ | _ | m'; · exact absurd i.pos (Nat.lt_irrefl 0)
  · simp
  · simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m' + 2)]

/-- Set of `k`-ary `m`-tuples `x` realizing the cyclic disagreement pattern `b`. -/
def cyclicBlockPatterns (m k : ℕ) (b : Fin m → Bool) : Finset (Fin m → Fin k) :=
  Finset.univ.filter fun x ↦ disagreeTuple x = b
theorem cyclicBlockPatterns_def (m k : ℕ) (b : Fin m → Bool) :
    cyclicBlockPatterns m k b = Finset.univ.filter fun x ↦ disagreeTuple x = b := by rfl
@[simp] theorem mem_cyclicBlockPatterns {m k : ℕ} (b : Fin m → Bool) (x : Fin m → Fin k) :
    x ∈ cyclicBlockPatterns m k b ↔ disagreeTuple x = b := by simp [cyclicBlockPatterns]

/-- Number of cyclic consecutive disagreements `x i ≠ x ((i + 1) mod m)`. -/
def disagreeCount {m k : ℕ} (x : Fin m → Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ x i ≠ x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩).card
theorem disagreeCount_def {m k : ℕ} (x : Fin m → Fin k) : disagreeCount x =
    (Finset.univ.filter fun i : Fin m ↦ x i ≠ x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩).card :=
  by rfl
theorem disagreeCount_eq_card_true {m k : ℕ} (x : Fin m → Fin k) : disagreeCount x =
    (Finset.univ.filter fun i : Fin m ↦ disagreeTuple x i = true).card := by
  simp [disagreeCount, disagreeTuple_apply]

/-- Number of cyclic consecutive agreements `x i = x ((i + 1) mod m)`. -/
def agreeCount {m k : ℕ} (x : Fin m → Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ x i = x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩).card
theorem agreeCount_def {m k : ℕ} (x : Fin m → Fin k) : agreeCount x =
    (Finset.univ.filter fun i : Fin m ↦ x i = x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩).card :=
  by rfl
theorem agreeCount_add_disagreeCount {m k : ℕ} (x : Fin m → Fin k) :
    agreeCount x + disagreeCount x = m := by
  simpa [agreeCount_def, disagreeCount_def, ne_eq, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i ↦ x i = x ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩)

private noncomputable def allOnesMat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ 1

private lemma allOnesMat_sub_one_pow {k : ℕ} (hk : 1 ≤ k) (s : ℕ) : (allOnesMat k - 1) ^ s =
    (((k - 1 : ℝ) ^ s - (-1 : ℝ) ^ s) / (k : ℝ)) • allOnesMat k + (-1 : ℝ) ^ s • (1 : _) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : allOnesMat k * allOnesMat k = (k : ℝ) • allOnesMat k := by
    ext i j; simp [allOnesMat, Matrix.mul_apply]
  induction s with
  | zero => ext i j; simp [allOnesMat]
  | succ s ih =>
    rw [pow_succ, ih]; simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, hmul, smul_smul]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnesMat,
      Matrix.of_apply, Matrix.one_apply]; split_ifs <;> · field_simp [hk0]; ring

private def IsValidChain {l k : ℕ} (b : Fin l → Bool) (y : Fin (l + 1) → Fin k) : Prop :=
  ∀ j : Fin l, (y j.castSucc != y j.succ) = b j

private lemma card_chain_eq_pow_entry {k : ℕ} : ∀ (l : ℕ) (b : Fin l → Bool) (c₀ c : Fin k),
    ((@Fintype.card {y : Fin (l + 1) → Fin k //
        y 0 = c₀ ∧ y (Fin.last l) = c ∧ IsValidChain b y}
      (by classical exact inferInstance) : ℕ) : ℝ) =
    ((allOnesMat k - 1) ^ (Finset.univ.filter fun j : Fin l ↦ b j = true).card) c₀ c
  | 0, _, c₀, c => by
    classical
    by_cases hcc : c₀ = c
    · subst hcc; rw [Fintype.card_eq_one_iff.2 ⟨⟨fun _ ↦ c₀, rfl, rfl, fun j ↦ j.elim0⟩,
        fun ⟨_, hy0, _⟩ ↦ Subtype.ext (funext fun j ↦ (Fin.eq_zero j).symm ▸ hy0)⟩]; simp
    · rw [Fintype.card_eq_zero_iff.2 ⟨fun ⟨_, h0', h1', _⟩ ↦ hcc (h0'.symm.trans
        (by simpa [show (Fin.last 0 : Fin 1) = 0 from rfl] using h1'))⟩]; simp [hcc]
  | l + 1, b, c₀, c => by
    classical
    let e : {y : Fin (l + 2) → Fin k //
          y 0 = c₀ ∧ y (Fin.last (l + 1)) = c ∧ IsValidChain b y} ≃
        Σ c' : {c' : Fin k // (c' != c) = b (Fin.last l)}, {z : Fin (l + 1) → Fin k //
          z 0 = c₀ ∧ z (Fin.last l) = c'.1 ∧ IsValidChain (Fin.init b) z} :=
      { toFun := fun ⟨y, hy0, hyl, hy⟩ ↦ ⟨⟨y (Fin.last l).castSucc,
          by rw [← hyl, ← Fin.succ_last l]; exact hy (Fin.last l)⟩,
          ⟨Fin.init y, by rw [Fin.init_def]; exact hy0, rfl, fun i ↦ hy i.castSucc⟩⟩
        invFun := fun ⟨⟨c', hc'⟩, ⟨z, hz0, hzl, hz⟩⟩ ↦ ⟨Fin.snoc (α := fun _ ↦ Fin k) z c,
          by simpa [Fin.snoc_castSucc] using hz0, Fin.snoc_last _ _, Fin.lastCases
            (by rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hzl]; exact hc')
            fun i ↦ by rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]; exact hz i⟩
        left_inv := fun ⟨y, _, hyl, _⟩ ↦ Subtype.ext (hyl ▸ Fin.snoc_init_self y)
        right_inv := fun ⟨⟨c', _⟩, ⟨z, _, hzl, _⟩⟩ ↦ by
          have hf : Fin.snoc (α := fun _ ↦ Fin k) z c (Fin.last l).castSucc = c' := by
            rw [Fin.snoc_castSucc]; exact hzl
          exact Sigma.ext (Subtype.ext hf) ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hf])).2
            (by dsimp; exact Fin.init_snoc _ _)) }
    trans ∑ c' : Fin k, (if (c' != c) = b (Fin.last l) then 1 else 0) * ((allOnesMat k - 1) ^
        (Finset.univ.filter fun j : Fin l ↦ Fin.init b j = true).card) c₀ c'
    · rw [Fintype.card_congr e, Fintype.card_sigma]; push_cast
      simp_rw [card_chain_eq_pow_entry l (Fin.init b) c₀]
      rw [← Finset.sum_subtype (Finset.univ.filter fun c' : Fin k ↦
        (c' != c) = b (Fin.last l)) (by simp)]; simp [Finset.sum_filter]
    · rw [show (Finset.univ.filter fun j : Fin (l + 1) ↦ b j = true).card =
          (Finset.univ.filter fun j : Fin l ↦ Fin.init b j = true).card +
            if b (Fin.last l) = true then 1 else 0 by
          simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]; rfl]
      cases b (Fin.last l); · simp
      simp only [↓reduceIte, pow_succ, Matrix.mul_apply, Matrix.sub_apply, allOnesMat,
        Matrix.of_apply, Matrix.one_apply, bne_iff_ne]
      exact Finset.sum_congr rfl fun c' _ ↦ by by_cases hcc' : c' = c <;> simp [hcc', mul_comm]

private lemma card_cyclicBlockPatterns_aux {m k : ℕ} (hm : 0 < m) (b : Fin m → Bool) :
    ((cyclicBlockPatterns m k b).card : ℝ) =
      ((allOnesMat k - 1) ^ (Finset.univ.filter fun j : Fin m ↦ b j = true).card).trace := by
  classical
  have hwrap (x : Fin m → Fin k) (j : Fin m) : Fin.snoc (α := fun _ ↦ Fin k) x (x ⟨0, hm⟩)
      j.succ = x ⟨(j.1 + 1) % m, Nat.mod_lt _ j.pos⟩ := by
    by_cases hj : j.1 + 1 < m
    · rw [show j.succ = (⟨j.1 + 1, hj⟩ : Fin m).castSucc from rfl, Fin.snoc_castSucc]
      congr 1; ext; exact (Nat.mod_eq_of_lt hj).symm
    · have hj_eq : j.1 + 1 = m := by omega
      rw [show j.succ = Fin.last m from Fin.ext (by simpa using hj_eq), Fin.snoc_last]
      congr 1; ext; simp [hj_eq]
  let e : {x : Fin m → Fin k // x ∈ cyclicBlockPatterns m k b} ≃ Σ c₀ : Fin k,
      {y : Fin (m + 1) → Fin k // y 0 = c₀ ∧ y (Fin.last m) = c₀ ∧ IsValidChain b y} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x ⟨0, hm⟩, ⟨Fin.snoc (α := fun _ ↦ Fin k) x (x ⟨0, hm⟩),
        by rw [show (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from rfl, Fin.snoc_castSucc],
        Fin.snoc_last _ _, fun j ↦ by
          rw [Fin.snoc_castSucc, hwrap x j]; exact congrFun ((mem_cyclicBlockPatterns b x).1 hx) j⟩⟩
      invFun := fun ⟨_, ⟨p, hp0, hplast, hpval⟩⟩ ↦
        ⟨Fin.init p, (mem_cyclicBlockPatterns b _).2 (funext fun j ↦ by
          have heq : p = Fin.snoc (α := fun _ ↦ Fin k) (Fin.init p) (Fin.init p ⟨0, hm⟩) := by
            rw [show Fin.init p ⟨0, hm⟩ = p 0 from rfl, hp0, ← hplast]
            exact (Fin.snoc_init_self p).symm
          have hj := hpval j; rwa [heq, Fin.snoc_castSucc, hwrap (Fin.init p) j] at hj)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun ⟨c₀, ⟨p, hp0, hplast, _⟩⟩ ↦ by
        have hi0 : Fin.init p ⟨0, hm⟩ = c₀ := hp0
        refine Sigma.ext hi0 ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hi0])).2 ?_)
        dsimp; rw [hi0, ← hplast]; exact Fin.snoc_init_self p }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  dsimp [Matrix.trace, Matrix.diag]; push_cast
  exact Finset.sum_congr rfl fun c₀ _ ↦ card_chain_eq_pow_entry m b c₀ c₀

/-- Exact real cardinality formula for `cyclicBlockPatterns`. -/
theorem card_cyclicBlockPatterns_real {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) (b : Fin m → Bool) :
    ((cyclicBlockPatterns m k b).card : ℝ) =
      ((k - 1 : ℝ)) ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card +
        (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card * (k - 1 : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [card_cyclicBlockPatterns_aux hm b, allOnesMat_sub_one_pow hk, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul,
    show (allOnesMat k).trace = (k : ℝ) by simp [Matrix.trace, allOnesMat],
    show (1 : Matrix (Fin k) (Fin k) ℝ).trace = (k : ℝ) by simp [Matrix.trace],
    smul_eq_mul, smul_eq_mul]; field_simp [hk0]; ring

/-- Exact integer cardinality formula for `cyclicBlockPatterns`. -/
theorem card_cyclicBlockPatterns_int {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) (b : Fin m → Bool) :
    ((cyclicBlockPatterns m k b).card : ℤ) =
      ((k : ℤ) - 1) ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card +
        (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card * ((k : ℤ) - 1) := by
  exact_mod_cast card_cyclicBlockPatterns_real hm hk b

/-- Natural-number cardinality of `cyclicBlockPatterns` when disagreements are even. -/
theorem card_cyclicBlockPatterns_of_even {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : Fin m → Bool}
    (hp : Even (Finset.univ.filter fun i : Fin m ↦ b i = true).card) :
    (cyclicBlockPatterns m k b).card =
      (k - 1) ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card + (k - 1) := by
  have hZ := card_cyclicBlockPatterns_int hm (by omega : 1 ≤ k) b
  rw [hp.neg_one_pow, one_mul] at hZ; zify [show 1 ≤ k by omega]; exact hZ

/-- Natural-number cardinality of `cyclicBlockPatterns` when disagreements are odd. -/
theorem card_cyclicBlockPatterns_of_odd {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : Fin m → Bool}
    (hp : Odd (Finset.univ.filter fun i : Fin m ↦ b i = true).card) :
    (cyclicBlockPatterns m k b).card =
      (k - 1) ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card - (k - 1) := by
  have hZ := card_cyclicBlockPatterns_int hm (by omega : 1 ≤ k) b
  rw [hp.neg_one_pow, neg_one_mul] at hZ
  have hpos : 1 ≤ (Finset.univ.filter fun i : Fin m ↦ b i = true).card := by rcases hp; omega
  have hle : k - 1 ≤ (k - 1) ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card :=
    Nat.le_self_pow (by omega) _
  zify [show 1 ≤ k by omega, hle]; linarith

private lemma card_filter_bool_eq (m p : ℕ) : (Finset.univ.filter fun b : Fin m → Bool ↦
    (Finset.univ.filter fun i : Fin m ↦ b i = true).card = p).card = Nat.choose m p := by
  rw [show Nat.choose m p = ((Finset.univ : Finset (Fin m)).powersetCard p).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  exact Finset.card_bij (fun b _ ↦ Finset.univ.filter fun i : Fin m ↦ b i = true)
    (fun b hb ↦ Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hb).2⟩)
    (fun b₁ _ b₂ _ h ↦ funext fun i ↦ by
      have hi := Finset.ext_iff.1 h i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp_all)
    (fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      simpa using (Finset.mem_powersetCard.1 hs).2, by ext i; simp⟩)

/-- Sum of `|S_k(b)|` over all cyclic disagreement patterns `b` with `p` true entries. -/
theorem sum_card_cyclicBlockPatterns_real {m k p : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦
        (Finset.univ.filter fun i : Fin m ↦ b i = true).card = p),
      ((cyclicBlockPatterns m k b).card : ℝ)) =
      (Nat.choose m p : ℝ) * (((k - 1 : ℝ)) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ)) := by
  rw [Finset.sum_congr rfl fun b hb ↦ by
      rw [card_cyclicBlockPatterns_real hm hk b, (Finset.mem_filter.1 hb).2],
    Finset.sum_const, nsmul_eq_mul, card_filter_bool_eq]

/-- Total count of `k`-ary `m`-tuples with `p` cyclic disagreements. -/
theorem card_filter_disagreeCount_real {m k p : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    ((Finset.univ.filter fun x : Fin m → Fin k ↦ disagreeCount x = p).card : ℝ) =
      (Nat.choose m p : ℝ) * (((k - 1 : ℝ)) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ)) := by
  let B := Finset.univ.filter fun b : Fin m → Bool ↦
    (Finset.univ.filter fun i : Fin m ↦ b i = true).card = p
  have hunion : (Finset.univ.filter fun x : Fin m → Fin k ↦ disagreeCount x = p) =
      B.biUnion (cyclicBlockPatterns m k) := by
    ext x; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_cyclicBlockPatterns]
    exact ⟨fun hx ↦ ⟨disagreeTuple x, by rwa [← disagreeCount_eq_card_true], rfl⟩,
      fun ⟨_, _, rfl⟩ ↦ by rwa [disagreeCount_eq_card_true]⟩
  rw [hunion, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ h1 h2 ↦ hne
    ((mem_cyclicBlockPatterns _ _).1 h1 |>.symm.trans ((mem_cyclicBlockPatterns _ _).1 h2))]
  push_cast; exact sum_card_cyclicBlockPatterns_real hm hk

/-! ### Circular permutations and balanced-cluster closed walk counts -/

/-- Circular permutations of size `m` from `n` vertices (`Fin m ↪ Fin n`). -/
abbrev CircularPerm (n m : ℕ) : Type := Fin m ↪ Fin n
theorem card_circularPerm (n m : ℕ) : Fintype.card (CircularPerm n m) = n.descFactorial m := by
  simp [Fintype.card_embedding_eq]

/-- Collision-count bound `2 * (n^m - (Fin m ↪ Fin n).card) ≤ m * (m - 1) * n^(m - 1)`. -/
theorem two_mul_pow_sub_card_circularPerm_le (n m : ℕ) :
    2 * (n ^ m - Fintype.card (CircularPerm n m)) ≤ m * (m - 1) * n ^ (m - 1) := by
  rw [card_circularPerm]; induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | k; · simp
    by_cases hkn : k + 1 ≤ n
    · have hle := Nat.descFactorial_le_pow n (k + 1)
      have hstep : n ^ (k + 2) - n.descFactorial (k + 2) =
          n * (n ^ (k + 1) - n.descFactorial (k + 1)) + (k + 1) * n.descFactorial (k + 1) := by
        rw [Nat.descFactorial_succ n (k + 1), pow_succ' n (k + 1), Nat.sub_mul]
        generalize n.descFactorial (k + 1) = D at hle ⊢; generalize n ^ (k + 1) = P at hle ⊢
        have h2 := Nat.mul_le_mul_right D hkn; have h3 := Nat.mul_le_mul_left n hle
        zify [hle, h2, h3, (Nat.sub_le _ _).trans h3]; ring
      have h1 : 2 * (n * (n ^ (k + 1) - n.descFactorial (k + 1))) ≤
          (k + 1) * k * n ^ (k + 1) :=
        calc _ = n * (2 * (n ^ (k + 1) - n.descFactorial (k + 1))) := by ring
          _ ≤ n * ((k + 1) * k * n ^ k) := Nat.mul_le_mul_left n (by simpa using ih)
          _ = (k + 1) * k * n ^ (k + 1) := by rw [pow_succ']; ring
      have h2 : 2 * ((k + 1) * n.descFactorial (k + 1)) ≤ 2 * (k + 1) * n ^ (k + 1) := by
        nlinarith [hle]
      rw [show k + 1 + 1 = k + 2 from rfl, hstep, mul_add]
      exact (add_le_add h1 h2).trans_eq (by simp; ring)
    · rw [show k + 1 + 1 = k + 2 from rfl, Nat.descFactorial_eq_zero_iff_lt.2 (by omega),
        Nat.sub_zero, pow_succ', show 2 * (n * n ^ (k + 1)) = 2 * n * n ^ (k + 1) by ring]
      exact (Nat.mul_le_mul_right _ (by nlinarith : 2 * n ≤ (k + 2) * (k + 1))).trans_eq (by simp)

/-- Real collision tail bound `n^m - (Fin m ↪ Fin n).card ≤ m * (m - 1) * n^(m - 1) / 2`. -/
theorem pow_sub_card_circularPerm_le_real (n m : ℕ) : (n : ℝ) ^ m -
    (Fintype.card (CircularPerm n m) : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) ^ (m - 1) / 2 := by
  rcases m with _ | k; · simp
  have hle : Fintype.card (CircularPerm n (k + 1)) ≤ n ^ (k + 1) := by
    rw [card_circularPerm]; exact Nat.descFactorial_le_pow n (k + 1)
  have hnat : ((2 * (n ^ (k + 1) - Fintype.card (CircularPerm n (k + 1))) : ℕ) : ℝ) ≤
      (((k + 1) * k * n ^ k : ℕ) : ℝ) := by
    exact_mod_cast (by simpa using two_mul_pow_sub_card_circularPerm_le n (k + 1))
  rw [Nat.cast_mul, Nat.cast_sub hle] at hnat
  simp only [Nat.add_sub_cancel]; push_cast at hnat ⊢; linarith

/-- Frequency of community `c` in a cluster-pattern tuple `x : Fin m → Fin k`. -/
def blockFiberCount {m k : ℕ} (x : Fin m → Fin k) (c : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ x j = c).card
theorem blockFiberCount_def {m k : ℕ} (x : Fin m → Fin k) (c : Fin k) :
    blockFiberCount x c = (Finset.univ.filter fun j : Fin m ↦ x j = c).card := by rfl
@[simp] theorem sum_blockFiberCount {m k : ℕ} (x : Fin m → Fin k) :
    ∑ c : Fin k, blockFiberCount x c = m := by
  simp_rw [blockFiberCount_def]
  rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ h1 h2 ↦
    hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2),
    show Finset.univ.biUnion (fun c : Fin k ↦ Finset.univ.filter fun j : Fin m ↦ x j = c) =
      Finset.univ by ext j; simp, Finset.card_fin]

/-- Exact fiber-falling-factorial formula for circular permutations projecting to `x`. -/
theorem card_circularPerm_comp_eq {n m k : ℕ} (σ : Fin n → Fin k) (x : Fin m → Fin k) :
    (Finset.univ.filter fun α : CircularPerm n m ↦ ∀ j : Fin m, σ (α j) = x j).card =
      ∏ c : Fin k,
        (Finset.univ.filter fun v : Fin n ↦ σ v = c).card.descFactorial (blockFiberCount x c) := by
  classical
  let e : {α : CircularPerm n m // ∀ j : Fin m, σ (α j) = x j} ≃
      (∀ c : Fin k, {j : Fin m // x j = c} ↪ {v : Fin n // σ v = c}) :=
    { toFun := fun ⟨α, hα⟩ c ↦ ⟨fun j ↦ ⟨α j.1, by simp [hα j.1, j.2]⟩,
        fun _ _ h ↦ Subtype.ext (α.injective (congrArg Subtype.val h))⟩
      invFun := fun f ↦ ⟨⟨fun j ↦ (f (x j) ⟨j, rfl⟩).1, fun j₁ j₂ h ↦ by
        have hc : x j₁ = x j₂ :=
          (f (x j₁) ⟨j₁, rfl⟩).2.symm.trans ((congrArg σ h).trans (f (x j₂) ⟨j₂, rfl⟩).2)
        have h' : ∀ c (hc' : x j₂ = c), (f c ⟨j₂, hc'⟩).1 = (f (x j₂) ⟨j₂, rfl⟩).1 :=
          fun c hc' ↦ by subst hc'; rfl
        exact congrArg Subtype.val ((f (x j₁)).injective
          (Subtype.ext (h.trans (h' (x j₁) hc.symm).symm)))⟩, fun j ↦ (f (x j) ⟨j, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext j; rfl
      right_inv := fun _ ↦ funext fun _ ↦ DFunLike.ext _ _ fun ⟨_, hj⟩ ↦ by subst hj; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Fintype.card_embedding_eq, Fintype.card_subtype, Fintype.card_subtype, blockFiberCount_def]

/-- Falling-factorial formula for balanced community assignments `σ : Fin (k * N) → Fin k`. -/
theorem card_circularPerm_comp_eq_balanced {N m k : ℕ} (hk : 1 ≤ k)
    {σ : Fin (k * N) → Fin k} (hσ : IsBalancedAssignment σ) (x : Fin m → Fin k) :
    (Finset.univ.filter fun α : CircularPerm (k * N) m ↦ ∀ j : Fin m, σ (α j) = x j).card =
      ∏ c : Fin k, N.descFactorial (blockFiberCount x c) := by
  rw [card_circularPerm_comp_eq]; exact Finset.prod_congr rfl fun c _ ↦ by
    rw [isBalancedAssignment_card_eq hσ c, Nat.mul_div_cancel_left N (by omega)]

/-- Exact closed-walk count with `m - p` intra-community steps for balanced assignments. -/
theorem card_circularPerm_agreeCount_eq_sum {N m k p : ℕ} (hk : 1 ≤ k) (hp : p ≤ m)
    {σ : Fin (k * N) → Fin k} (hσ : IsBalancedAssignment σ) :
    (Finset.univ.filter fun α : CircularPerm (k * N) m ↦
        agreeCount (fun j ↦ σ (α j)) = m - p).card =
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin k ↦ disagreeCount x = p),
        ∏ c : Fin k, N.descFactorial (blockFiberCount x c) := by
  classical
  let X := Finset.univ.filter fun x : Fin m → Fin k ↦ disagreeCount x = p
  let F (x : Fin m → Fin k) :=
    Finset.univ.filter fun α : CircularPerm (k * N) m ↦ ∀ j : Fin m, σ (α j) = x j
  have hunion : (Finset.univ.filter fun α : CircularPerm (k * N) m ↦
      agreeCount (fun j ↦ σ (α j)) = m - p) = X.biUnion F := by
    ext α; simp only [X, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    have hsum := agreeCount_add_disagreeCount (fun j ↦ σ (α j))
    exact ⟨fun _ ↦ ⟨fun j ↦ σ (α j), by omega, fun _ ↦ rfl⟩, fun ⟨x, _, hα⟩ ↦ by
      have heq : (fun j ↦ σ (α j)) = x := funext hα; rw [heq] at hsum ⊢; omega⟩
  have hdisj : Set.PairwiseDisjoint (X : Set (Fin m → Fin k)) F :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun α h1 h2 ↦ hne
      (funext fun j ↦ (Finset.mem_filter.1 h1).2 j |>.symm.trans ((Finset.mem_filter.1 h2).2 j))
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun x _ ↦ card_circularPerm_comp_eq_balanced hk hσ x

private lemma prod_descFactorial_error_le {ι : Type*} (N : ℕ) (f : ι → ℕ) (s : Finset ι) :
    2 * (N ^ (∑ c ∈ s, f c) - ∏ c ∈ s, N.descFactorial (f c)) ≤
      (∑ c ∈ s, f c) * (∑ c ∈ s, f c - 1) * N ^ (∑ c ∈ s, f c - 1) := by
  classical
  have hle : ∀ t : Finset ι, ∏ c ∈ t, N.descFactorial (f c) ≤ N ^ (∑ c ∈ t, f c) := fun t ↦ by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun c _ ↦ Nat.descFactorial_le_pow N (f c)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c₀ s hc₀ ih =>
    rw [Finset.sum_insert hc₀, Finset.prod_insert hc₀]
    set a := f c₀; set b := ∑ c ∈ s, f c; set P := ∏ c ∈ s, N.descFactorial (f c)
    have hPa : N.descFactorial a ≤ N ^ a := Nat.descFactorial_le_pow N a
    have hPb : P ≤ N ^ b := hle s
    have ha := two_mul_pow_sub_card_circularPerm_le N a; rw [card_circularPerm] at ha
    rcases Nat.eq_zero_or_pos a with ha0 | ha1; · simpa [ha0] using ih
    rcases Nat.eq_zero_or_pos b with hb0 | hb1
    · have hP1 : P = 1 := Finset.prod_eq_one fun c hc ↦ by
        rw [Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc).trans_eq
          hb0), Nat.descFactorial_zero]
      simpa [hb0, hP1] using ha
    have hmul : 2 * (N ^ (a + b) - N.descFactorial a * P) =
        2 * (N ^ a - N.descFactorial a) * N ^ b + N.descFactorial a * (2 * (N ^ b - P)) := by
      have h1 : N.descFactorial a * P ≤ N.descFactorial a * N ^ b := Nat.mul_le_mul_left _ hPb
      have h2 : N.descFactorial a * N ^ b ≤ N ^ a * N ^ b := Nat.mul_le_mul_right _ hPa
      rw [pow_add]; zify [hPa, hPb, h1, h2, h1.trans h2]; ring
    have hp1 : N ^ (a - 1) * N ^ b = N ^ (a + b - 1) := by rw [← pow_add]; congr 1; omega
    have hp2 : N ^ a * N ^ (b - 1) = N ^ (a + b - 1) := by rw [← pow_add]; congr 1; omega
    have ht1 : 2 * (N ^ a - N.descFactorial a) * N ^ b ≤ a * (a - 1) * N ^ (a + b - 1) :=
      (Nat.mul_le_mul_right (N ^ b) ha).trans_eq (by rw [← hp1]; ring)
    have ht2 : N.descFactorial a * (2 * (N ^ b - P)) ≤ b * (b - 1) * N ^ (a + b - 1) :=
      (Nat.mul_le_mul hPa ih).trans_eq (by rw [← hp2]; ring)
    have hcoef : a * (a - 1) + b * (b - 1) ≤ (a + b) * (a + b - 1) := by
      zify [ha1, hb1, show 1 ≤ a + b by omega]; nlinarith
    exact (hmul ▸ add_le_add ht1 ht2).trans_eq (by ring) |>.trans (Nat.mul_le_mul_right _ hcoef)

/-- Explicit `O(N^(m - 1))` error bound for balanced-cluster circular walks. -/
theorem card_circularPerm_agreeCount_error_bound {N m k p : ℕ} (hm : 1 ≤ m) (hp : p ≤ m)
    (hk : 1 ≤ k) {σ : Fin (k * N) → Fin k} (hσ : IsBalancedAssignment σ) :
    |(Finset.univ.filter fun α : CircularPerm (k * N) m ↦
        agreeCount (fun j ↦ σ (α j)) = m - p).card -
      (N : ℝ) ^ m * (Nat.choose m p : ℝ) * (((k - 1 : ℝ)) ^ p + (-1 : ℝ) ^ p * (k - 1 : ℝ))| ≤
      (k : ℝ) ^ m * ((m : ℝ) * ((m : ℝ) - 1) / 2) * (N : ℝ) ^ (m - 1) := by
  rw [card_circularPerm_agreeCount_eq_sum hk hp hσ]
  let X := Finset.univ.filter fun x : Fin m → Fin k ↦ disagreeCount x = p
  have hle_prod : ∀ x : Fin m → Fin k,
      ∏ c : Fin k, N.descFactorial (blockFiberCount x c) ≤ N ^ m := fun x ↦ by
    rw [show N ^ m = ∏ c : Fin k, N ^ blockFiberCount x c by
      rw [Finset.prod_pow_eq_pow_sum, sum_blockFiberCount]]
    exact Finset.prod_le_prod fun c _ ↦ Nat.descFactorial_le_pow N _
  have hle_sum : ∑ x ∈ X, (∏ c : Fin k, (N.descFactorial (blockFiberCount x c) : ℝ)) ≤
      ∑ _x ∈ X, (N : ℝ) ^ m := Finset.sum_le_sum fun x _ ↦ by exact_mod_cast hle_prod x
  have hdiff : ∑ _x ∈ X, (N : ℝ) ^ m -
      ∑ x ∈ X, (∏ c : Fin k, (N.descFactorial (blockFiberCount x c) : ℝ)) ≤
      (X.card : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / 2 * (N : ℝ) ^ (m - 1)) := by
    rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have herr := prod_descFactorial_error_le N (blockFiberCount x) Finset.univ
    rw [sum_blockFiberCount] at herr
    have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hR : ((2 * (N ^ m - ∏ c : Fin k, N.descFactorial (blockFiberCount x c)) : ℕ) : ℝ) ≤
        ((m * (m - 1) * N ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast herr
    rw [Nat.cast_mul, Nat.cast_sub (hle_prod x)] at hR; push_cast at hR; rw [hm'] at hR; linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hXle : (X.card : ℝ) ≤ (k : ℝ) ^ m := by
    exact_mod_cast (Finset.card_le_univ X).trans_eq (by simp)
  rw [show ((∑ x ∈ X, ∏ c : Fin k, N.descFactorial (blockFiberCount x c) : ℕ) : ℝ) =
      ∑ x ∈ X, ∏ c : Fin k, (N.descFactorial (blockFiberCount x c) : ℝ) by push_cast; rfl,
    mul_assoc ((N : ℝ) ^ m), ← card_filter_disagreeCount_real (k := k) (p := p) hm hk,
    show (N : ℝ) ^ m * (X.card : ℝ) = ∑ _x ∈ X, (N : ℝ) ^ m by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm],
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle_sum)]
  exact hdiff.trans ((mul_le_mul_of_nonneg_right hXle (by positivity)).trans_eq (by ring))

/-! ### SBM torus Fourier coefficients and spectral separation conditions -/

/-- At integer multiples of `π`, `Real.sinc (π * k)` is `1` for `k = 0` and `0` otherwise. -/
theorem real_sinc_int_mul_pi (k : ℤ) :
    Real.sinc (Real.pi * (k : ℝ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0; · simp [hk]
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.2 hk)),
    mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi, zero_div]; simp [hk]

private lemma intervalIntegral_fourier_neg (k : ℤ) {r : ℝ} (hr0 : 0 < r) :
    ∫ x in (-r)..r, fourier (-k) (x : UnitAddCircle) =
      ((2 * r * Real.sinc (2 * Real.pi * r * (k : ℝ)) : ℝ) : ℂ) := by
  rw [show (fun x : ℝ ↦ fourier (-k) (x : UnitAddCircle)) =
      fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * k * x) by
    ext x; rw [fourier_coe_apply]; simp only [Int.cast_neg]; push_cast; ring]
  by_cases hk : k = 0; · subst hk; simp [Complex.real_smul]; ring
  have hk0 : (-2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
  have hd : ∀ x ∈ Set.uIcc (-r) r, HasDerivAt (fun t : ℝ ↦ Complex.exp
      (-2 * Real.pi * Complex.I * k * t) / (-2 * Real.pi * Complex.I * k))
      (Complex.exp (-2 * Real.pi * Complex.I * k * x)) x := fun x _ ↦ by
    convert ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-2 * Real.pi * Complex.I *
        (k : ℂ)) |> fun h ↦ by simpa using h : HasDerivAt (fun t : ℝ ↦
          -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) _ x).cexp.div_const
      (-2 * Real.pi * Complex.I * (k : ℂ)) using 1; field_simp [hk0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hpi : 2 * Real.pi * r * (k : ℝ) ≠ 0 := by simp [Real.pi_ne_zero, hr0.ne', hk]
  rw [show (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ)) =
      ((-(2 * Real.pi * r * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (-2 * Real.pi * Complex.I * (k : ℂ) * ((-r : ℝ) : ℂ)) =
      ((2 * Real.pi * r * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Real.sinc_of_ne_zero hpi]
  push_cast; field_simp [hk0, hpi, hr0.ne']; ring

/-- 1D torus integral of the Fourier character `fourier (-k)` on `UnitAddCircle`. -/
theorem integral_fourier_neg_unitAddCircle (k : ℤ) :
    ∫ u : UnitAddCircle, fourier (-k) u = (Real.sinc (Real.pi * (k : ℝ)) : ℂ) := by
  rw [← UnitAddCircle.intervalIntegral_preimage (-(1 / 2 : ℝ)) (fun u ↦ fourier (-k) u),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, intervalIntegral_fourier_neg k (by norm_num)]
  congr 2; ring_nf

/-- Complex Fourier coefficient of a constant function on `UnitAddTorus (Fin d)`. -/
theorem mFourierCoeff_const (d : ℕ) (p : ℝ) (z : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ (p : ℂ)) z =
      (p : ℂ) * ∏ j : Fin d, (Real.sinc (Real.pi * (z j : ℝ)) : ℂ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    show (fun x : UnitAddTorus (Fin d) ↦ mFourier (-z) x • (p : ℂ)) =
      fun x ↦ (∏ j : Fin d, fourier (-z j) (x j)) * (p : ℂ) from rfl,
    integral_mul_const, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
    MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [show (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume by
      simp [AddCircle.volume_eq_smul_haarAddCircle],
    integral_fourier_neg_unitAddCircle]; ring

/-- Real Fourier coefficient of a constant function on `UnitAddTorus (Fin d)`. -/
theorem realFourierCoeff_const (d : ℕ) (p : ℝ) (z : Fin d → ℤ) : realFourierCoeff
    (fun _ : UnitAddTorus (Fin d) ↦ p) z = p * ∏ j : Fin d, Real.sinc (Real.pi * (z j : ℝ)) := by
  rw [realFourierCoeff_def, mFourierCoeff_const]; norm_cast

theorem realFourierCoeff_const_eq_ite (d : ℕ) (p : ℝ) (z : Fin d → ℤ) :
    realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p) z = if z = 0 then p else 0 := by
  rw [realFourierCoeff_const]; simp_rw [real_sinc_int_mul_pi]
  by_cases hz : z = 0; · subst hz; simp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  rw [ite_eq_right_iff.2 (fun h ↦ absurd h hz), Finset.prod_eq_zero (Finset.mem_univ j)
    (ite_eq_right_iff.2 fun h ↦ absurd h (by simpa using hj)), mul_zero]

theorem expectedDensity_const (d : ℕ) (p : ℝ) :
    expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p) = p := by
  rw [← realFourierCoeff_zero_eq_expectedDensity, realFourierCoeff_const_eq_ite]; simp

/-- Constant SBM kernels satisfy the first Fourier separation condition when `k ≥ 2`, `p_out > 0`,
and `p_in ≠ p_out`. -/
theorem sbm_cond_24 {d k : ℕ} (hk : 2 ≤ k) {p_in p_out : ℝ} (hp_out : 0 < p_out)
    (hne : p_in ≠ p_out) (z : Fin d → ℤ) :
    realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_in) z +
        ((k - 1 : ℕ) : ℝ) * realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_out) z ≠
      expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_in) -
        expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_out) := by
  simp_rw [realFourierCoeff_const_eq_ite, expectedDensity_const]
  by_cases hz : z = 0
  · simp only [hz, ↓reduceIte]; rw [Nat.cast_sub (by omega), Nat.cast_one]; intro h
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact absurd (by linarith : (k : ℝ) * p_out = 0) (mul_pos hkpos hp_out).ne'
  · simp only [hz, ↓reduceIte, mul_zero, add_zero]; exact Ne.symm (sub_ne_zero.2 hne)

/-- Constant SBM kernels satisfy the second Fourier separation condition when `p_in ≠ p_out`. -/
theorem sbm_cond_25 {d : ℕ} {p_in p_out : ℝ} (hne : p_in ≠ p_out) {z : Fin d → ℤ} (hz : z ≠ 0) :
    realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_in) z -
        realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_out) z ≠
      expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_in) -
        expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_out) := by
  simp_rw [realFourierCoeff_const_eq_ite, expectedDensity_const]
  simp only [hz, ↓reduceIte, sub_self]; exact Ne.symm (sub_ne_zero.2 hne)

/-- Full verification of the Stochastic Block Model kernel boundedness, zero-mode normalization,
and Fourier separation hypotheses for `0 ≤ p_in ≤ 1`, `0 < p_out ≤ 1`, `p_in ≠ p_out`, `2 ≤ k`. -/
theorem sbm_satisfies_conditions {d k : ℕ} (hk : 2 ≤ k) {p_in p_out : ℝ}
    (hp_in0 : 0 ≤ p_in) (hp_in1 : p_in ≤ 1) (hp_out0 : 0 < p_out) (hp_out1 : p_out ≤ 1)
    (hne : p_in ≠ p_out) :
    (∀ x : UnitAddTorus (Fin d), (fun _ ↦ p_in) x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x : UnitAddTorus (Fin d), (fun _ ↦ p_out) x ∈ Set.Icc (0 : ℝ) 1) ∧
    (realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_in) 0 = p_in ∧
      realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_out) 0 = p_out) ∧
    (∀ z : Fin d → ℤ,
      realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_in) z +
          ((k - 1 : ℕ) : ℝ) * realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_out) z ≠
        expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_in) -
          expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_out)) ∧
    (∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_in) z -
          realFourierCoeff (fun _ : UnitAddTorus (Fin d) ↦ p_out) z ≠
        expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_in) -
          expectedDensity (fun _ : UnitAddTorus (Fin d) ↦ p_out)) :=
  ⟨fun _ ↦ ⟨hp_in0, hp_in1⟩, fun _ ↦ ⟨hp_out0.le, hp_out1⟩,
    by simp [realFourierCoeff_const_eq_ite], sbm_cond_24 hk hp_out0 hne,
    fun _ hz ↦ sbm_cond_25 hne hz⟩

/-! ### GBM kernel, Fourier modes, counterexamples, and measure-zero theorem -/

/-- Geometric Block Model connectivity kernel `1(‖x‖_∞ ≤ r)` on `UnitAddTorus (Fin d)`. -/
noncomputable def gbmKernel {d : ℕ} (r : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  if ‖x‖ ≤ r then 1 else 0

theorem gbmKernel_def {d : ℕ} (r : ℝ) :
    gbmKernel (d := d) r = fun x ↦ if ‖x‖ ≤ r then 1 else 0 := by rfl

@[simp] theorem gbmKernel_apply {d : ℕ} (r : ℝ) (x : UnitAddTorus (Fin d)) :
    gbmKernel r x = if ‖x‖ ≤ r then 1 else 0 := by rfl

theorem gbmKernel_mem_Icc {d : ℕ} (r : ℝ) (x : UnitAddTorus (Fin d)) :
    gbmKernel r x ∈ Set.Icc (0 : ℝ) 1 := by by_cases h : ‖x‖ ≤ r <;> simp [gbmKernel, h]

theorem gbmKernel_neg {d : ℕ} (r : ℝ) (x : UnitAddTorus (Fin d)) :
    gbmKernel r (-x) = gbmKernel r x := by simp [gbmKernel]

theorem measurable_gbmKernel {d : ℕ} (r : ℝ) : Measurable (gbmKernel (d := d) r) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_const measurable_const

theorem gbmKernel_eq_one_of_half_le {d : ℕ} {r : ℝ} (hr : 1 / 2 ≤ r)
    (x : UnitAddTorus (Fin d)) : gbmKernel r x = 1 := by
  have hnorm : ‖x‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j ↦ by
    simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x j) one_ne_zero
  simp [gbmKernel, hnorm.trans hr]

/-- 1D torus integral of `fourier (-k) * 1_{‖u‖ ≤ r}` for `0 < r < 1 / 2`. -/
theorem integral_fourier_neg_indicator_unitAddCircle (k : ℤ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1 / 2) :
    ∫ u : UnitAddCircle, fourier (-k) u * (if ‖u‖ ≤ r then (1 : ℂ) else 0) =
      ((2 * r * Real.sinc (2 * Real.pi * r * (k : ℝ)) : ℝ) : ℂ) := by
  rw [← UnitAddCircle.intervalIntegral_preimage (-(1 / 2 : ℝ))
    (fun u ↦ fourier (-k) u * (if ‖u‖ ≤ r then (1 : ℂ) else 0)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, intervalIntegral.integral_of_le (by norm_num)]
  have hind : Set.EqOn (fun x : ℝ ↦ fourier (-k) (x : UnitAddCircle) *
        (if ‖(x : UnitAddCircle)‖ ≤ r then (1 : ℂ) else 0))
      ((Set.Icc (-r) r).indicator fun x : ℝ ↦ fourier (-k) (x : UnitAddCircle))
      (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) := fun x hx ↦ by
    have hnorm : ‖(x : UnitAddCircle)‖ = |x| := by
      rw [AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero, abs_one]
      exact abs_le.2 ⟨hx.1.le, hx.2⟩
    by_cases hcc : x ∈ Set.Icc (-r) r
    · simp [hnorm, abs_le.2 hcc, Set.indicator_of_mem hcc]
    · simp [hnorm, mt abs_le.1 hcc, Set.indicator_of_notMem hcc]
  have hsub : Set.Icc (-r) r ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hind,
    MeasureTheory.setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  exact intervalIntegral_fourier_neg k hr0

/-- Complex Fourier coefficient of `gbmKernel r` for `0 < r < 1 / 2`. -/
theorem mFourierCoeff_gbmKernel (d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (z : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ (gbmKernel r x : ℂ)) z =
      (((2 * r) ^ d * ∏ j : Fin d, Real.sinc (2 * Real.pi * r * (z j : ℝ)) : ℝ) : ℂ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hprod : ∀ x : UnitAddTorus (Fin d),
      (gbmKernel r x : ℂ) = ∏ j : Fin d, (if ‖x j‖ ≤ r then (1 : ℂ) else 0) := fun x ↦ by
    by_cases h : ∀ j : Fin d, ‖x j‖ ≤ r
    · simp [gbmKernel, (pi_norm_le_iff_of_nonneg hr0.le).2 h, h]
    · push Not at h; obtain ⟨j, hj⟩ := h
      rw [gbmKernel, ite_eq_right_iff.2 fun h' ↦ absurd ((pi_norm_le_iff_of_nonneg hr0.le).1 h' j)
          (not_le_of_gt hj), Finset.prod_eq_zero (Finset.mem_univ j)
          (ite_eq_right_iff.2 fun h' ↦ absurd h' (not_le_of_gt hj))]; simp
  have hpt : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-z) x • (gbmKernel r x : ℂ)) =
      fun x ↦ ∏ j : Fin d, (fourier (-z j) (x j) * if ‖x j‖ ≤ r then (1 : ℂ) else 0) := by
    ext x; rw [smul_eq_mul, hprod x]; exact (Finset.prod_mul_distrib).symm
  rw [hpt, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (u : UnitAddCircle) ↦ fourier (-z j) u * if ‖u‖ ≤ r then (1 : ℂ) else 0)
      (μ := fun _ ↦ AddCircle.haarAddCircle)]
  simp_rw [show (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume by
      simp [AddCircle.volume_eq_smul_haarAddCircle],
    integral_fourier_neg_indicator_unitAddCircle _ hr0 hr1, Complex.ofReal_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; push_cast; rfl

/-- Real Fourier coefficient of `gbmKernel r` for `0 < r < 1 / 2`. -/
theorem realFourierCoeff_gbmKernel (d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    (z : Fin d → ℤ) : realFourierCoeff (gbmKernel r) z =
      (2 * r) ^ d * ∏ j : Fin d, Real.sinc (2 * Real.pi * r * (z j : ℝ)) := by
  rw [realFourierCoeff_def, mFourierCoeff_gbmKernel d hr0 hr1 z, Complex.ofReal_re]

/-- Expected edge density `(2 * r)^d` for `gbmKernel r` with `0 < r < 1 / 2`. -/
theorem expectedDensity_gbmKernel (d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    expectedDensity (gbmKernel (d := d) r) = (2 * r) ^ d := by
  rw [← realFourierCoeff_zero_eq_expectedDensity, realFourierCoeff_gbmKernel d hr0 hr1 0]; simp

private lemma gbm_cond24_eq_of_half_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {r_in r_out : ℝ}
    (hr_in : 1 / 2 ≤ r_in) (hr_out : 1 / 2 ≤ r_out) :
    ∃ z : Fin d → ℤ, realFourierCoeff (gbmKernel r_in) z +
        ((k - 1 : ℕ) : ℝ) * realFourierCoeff (gbmKernel r_out) z =
      expectedDensity (gbmKernel (d := d) r_in) - expectedDensity (gbmKernel (d := d) r_out) := by
  refine ⟨fun _ ↦ 1, ?_⟩
  have hz : (fun _ : Fin d ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by simpa using congrFun h ⟨0, hd⟩
  simp_rw [funext (gbmKernel_eq_one_of_half_le hr_in),
    funext (gbmKernel_eq_one_of_half_le hr_out), realFourierCoeff_const_eq_ite,
    expectedDensity_const]; simp [hz]

/-- On `(0, 1)^2`, without restricting radii to `< 1 / 2`, every pair in
`{1/2 ≤ r_out < r_in < 1}` violates the first Fourier separation condition, giving 2D Lebesgue
measure at least `1 / 8`. -/
theorem errata_lemmaA3_large_radii {d k : ℕ} (hd : 1 ≤ d) :
    {p : ℝ × ℝ | 1 / 2 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < 1} ⊆
      {p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 | p.2 < p.1 ∧ ∃ z : Fin d → ℤ,
        realFourierCoeff (gbmKernel p.1) z +
            ((k - 1 : ℕ) : ℝ) * realFourierCoeff (gbmKernel p.2) z =
          expectedDensity (gbmKernel (d := d) p.1) -
            expectedDensity (gbmKernel (d := d) p.2)} ∧
    (1 / 8 : ℝ≥0∞) ≤
      volume {p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 | p.2 < p.1 ∧ ∃ z : Fin d → ℤ,
        realFourierCoeff (gbmKernel p.1) z +
            ((k - 1 : ℕ) : ℝ) * realFourierCoeff (gbmKernel p.2) z =
          expectedDensity (gbmKernel (d := d) p.1) -
            expectedDensity (gbmKernel (d := d) p.2)} := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 / 2 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < 1}
  refine ⟨?hsub, le_trans ?_ (measure_mono ?hsub)⟩
  case hsub =>
    rintro ⟨r_in, r_out⟩ ⟨hr_out, hlt, hr_in⟩
    exact ⟨⟨⟨by linarith, hr_in⟩, ⟨by linarith, by linarith⟩⟩, hlt,
      gbm_cond24_eq_of_half_le hd k (by linarith) hr_out⟩
  have hmT : MeasurableSet T := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))
  have hfib : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (x - 1 / 2)) x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' T = Set.Ico (1 / 2 : ℝ) x by
        ext y; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hx.2⟩⟩, Real.volume_Ico]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' T = ∅ by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2, h3⟩; exact hx ⟨by linarith, h3⟩, measure_empty]
  have hd' : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2 / 2) (x - 1 / 2) x := fun x _ ↦ by
    convert (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 2).div_const 2 using 1; ring
  have hlint : ∫⁻ x : ℝ, Set.indicator (Set.Ioo (1 / 2 : ℝ) 1)
      (fun x ↦ ENNReal.ofReal (x - 1 / 2)) x = ENNReal.ofReal (1 / 8 : ℝ) := by
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun x : ℝ ↦ x - 1 / 2).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦ sub_nonneg.2 hx.1.le),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  rw [Measure.volume_eq_prod, Measure.prod_apply hmT]; simp_rw [hfib]
  rw [hlint, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- On `(0, ∞)^2`, the set of GBM radii failing the first Fourier separation condition has
infinite 2D Lebesgue measure. -/
theorem errata_lemmaA3_Rplus_infinite_measure {d k : ℕ} (hd : 1 ≤ d) :
    volume {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | p.2 < p.1 ∧ ∃ z : Fin d → ℤ,
      realFourierCoeff (gbmKernel p.1) z +
          ((k - 1 : ℕ) : ℝ) * realFourierCoeff (gbmKernel p.2) z =
        expectedDensity (gbmKernel (d := d) p.1) -
          expectedDensity (gbmKernel (d := d) p.2)} = ⊤ := by
  refine top_unique ((?_ : volume (Set.Ioi (1 : ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 1) = ⊤) ▸
    measure_mono ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, Real.volume_Ioo]
    exact ENNReal.top_mul (by norm_num)
  · rintro ⟨r_in, r_out⟩ ⟨hr_in, hr_out⟩; simp only [Set.mem_Ioi, Set.mem_Ioo] at hr_in hr_out
    exact ⟨⟨show (0 : ℝ) < r_in by linarith, show (0 : ℝ) < r_out by linarith [hr_out.1]⟩,
      by dsimp; linarith [hr_out.2], gbm_cond24_eq_of_half_le hd k (by linarith) hr_out.1.le⟩

/-- Set of GBM radius pairs `(r_in, r_out) ∈ (0, 1 / 2)^2` with `r_out < r_in` failing either
spectral separation condition. -/
def gbmBadParams (d k : ℕ) : Set (ℝ × ℝ) :=
  {p ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2) | p.2 < p.1 ∧
    ((∃ z : Fin d → ℤ, realFourierCoeff (gbmKernel p.1) z +
          ((k - 1 : ℕ) : ℝ) * realFourierCoeff (gbmKernel p.2) z =
        expectedDensity (gbmKernel (d := d) p.1) - expectedDensity (gbmKernel (d := d) p.2)) ∨
      (∃ z : Fin d → ℤ, z ≠ 0 ∧ realFourierCoeff (gbmKernel p.1) z -
          realFourierCoeff (gbmKernel p.2) z =
        expectedDensity (gbmKernel (d := d) p.1) - expectedDensity (gbmKernel (d := d) p.2)))}

theorem gbmBadParams_def (d k : ℕ) :
    gbmBadParams d k = {p ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2) | p.2 < p.1 ∧
      ((∃ z : Fin d → ℤ, realFourierCoeff (gbmKernel p.1) z +
            ((k - 1 : ℕ) : ℝ) * realFourierCoeff (gbmKernel p.2) z =
          expectedDensity (gbmKernel (d := d) p.1) - expectedDensity (gbmKernel (d := d) p.2)) ∨
        (∃ z : Fin d → ℤ, z ≠ 0 ∧ realFourierCoeff (gbmKernel p.1) z -
            realFourierCoeff (gbmKernel p.2) z =
          expectedDensity (gbmKernel (d := d) p.1) - expectedDensity (gbmKernel (d := d) p.2)))} :=
  by rfl

theorem mem_gbmBadParams {d k : ℕ} {p : ℝ × ℝ} :
    p ∈ gbmBadParams d k ↔ p ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2) ∧ p.2 < p.1 ∧
      ((∃ z : Fin d → ℤ, realFourierCoeff (gbmKernel p.1) z +
            ((k - 1 : ℕ) : ℝ) * realFourierCoeff (gbmKernel p.2) z =
          expectedDensity (gbmKernel (d := d) p.1) - expectedDensity (gbmKernel (d := d) p.2)) ∨
        (∃ z : Fin d → ℤ, z ≠ 0 ∧ realFourierCoeff (gbmKernel p.1) z -
            realFourierCoeff (gbmKernel p.2) z =
          expectedDensity (gbmKernel (d := d) p.1) - expectedDensity (gbmKernel (d := d) p.2))) :=
  by rfl

private noncomputable def gbmH (d : ℕ) (c : ℂ) (z : Fin d → ℤ) (w : ℂ) : ℂ :=
  w ^ d * (1 + c * ∏ j : Fin d, PaperLib.Complex.sinc (2 * Real.pi * w * (z j : ℂ)))

private lemma analyticOnNhd_gbmH (d : ℕ) (c : ℂ) (z : Fin d → ℤ) :
    AnalyticOnNhd ℂ (gbmH d c z) Set.univ := fun w _ ↦
  (analyticAt_id.pow d).mul (analyticAt_const.add (analyticAt_const.mul (by
    convert Finset.analyticAt_prod (Finset.univ : Finset (Fin d)) fun j _ ↦
      (PaperLib.Complex.analyticAt_sinc _).comp (((analyticAt_const (v := (2 * (Real.pi : ℂ)))).mul
        analyticAt_id).mul (analyticAt_const (v := (z j : ℂ)))) using 1
    funext u; simp)))

private lemma gbmH_ofReal (d : ℕ) (c : ℝ) (z : Fin d → ℤ) (r : ℝ) :
    gbmH d (c : ℂ) z (r : ℂ) = ((r ^ d * (1 + c *
      ∏ j : Fin d, Real.sinc (2 * Real.pi * r * (z j : ℝ))) : ℝ) : ℂ) := by
  simp only [gbmH]; push_cast
  have hp : (∏ j : Fin d, PaperLib.Complex.sinc (2 * (Real.pi : ℂ) * (r : ℂ) * (z j : ℂ))) =
      ((∏ j : Fin d, Real.sinc (2 * Real.pi * r * (z j : ℝ)) : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← PaperLib.Complex.sinc_ofReal]; push_cast; rfl
  rw [hp]; push_cast; rfl

private lemma countable_gbm_level {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H Set.univ) (h0 : H 0 = 0)
    {w₀ : ℂ} (hw₀ : H w₀ ≠ 0) (c : ℂ) : Set.Countable {r : ℝ | H (r : ℂ) = c} := by
  have hne : ∃ w : ℂ, H w - c ≠ 0 := by
    by_cases hc : c = 0; · exact ⟨w₀, by simp [hc, hw₀]⟩
    · exact ⟨0, by simp [h0, hc]⟩
  obtain ⟨w, hw⟩ := hne
  have hdis : IsDiscrete {z : ℂ | H z - c = 0} := by
    simpa [Set.preimage] using isDiscrete_of_codiscreteWithin (U := Set.univ)
      (s := (fun z ↦ H z - c) ⁻¹' {0})
      ((hH.sub analyticOnNhd_const).preimage_zero_mem_codiscrete hw)
  simpa [sub_eq_zero] using
    ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdis).preimage
      Complex.ofReal_injective

/-- On `(0, 1 / 2)^2` with `r_out < r_in`, the set of GBM radius pairs failing either spectral
separation condition has Lebesgue measure zero. -/
theorem gbm_bad_params_measure_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    volume (gbmBadParams d k) = 0 := by
  let S (z : Fin d → ℤ) : Set (ℝ × ℝ) := (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ∩
    ({p : ℝ × ℝ | gbmH d (((k - 1 : ℕ) : ℝ) : ℂ) z (p.2 : ℂ) = gbmH d (-1 : ℝ) z (p.1 : ℂ)} ∪
      {p : ℝ × ℝ | gbmH d (-1 : ℝ) z (p.2 : ℂ) = gbmH d (-1 : ℝ) z (p.1 : ℂ)})
  have hsub : gbmBadParams d k ⊆ ⋃ z ∈ {z : Fin d → ℤ | z ≠ 0}, S z := by
    rintro ⟨r_in, r_out⟩ hp; rw [mem_gbmBadParams] at hp
    rcases hp with ⟨⟨⟨hr_in0, hr_in1⟩, ⟨hr_out0, hr_out1⟩⟩, _, hfail⟩
    dsimp only at hr_in0 hr_in1 hr_out0 hr_out1
    have hpow2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hFin := realFourierCoeff_gbmKernel d hr_in0 hr_in1
    have hFout := realFourierCoeff_gbmKernel d hr_out0 hr_out1
    have hDin := expectedDensity_gbmKernel d hr_in0 hr_in1
    have hDout := expectedDensity_gbmKernel d hr_out0 hr_out1
    have hH_eq : ∀ {c : ℝ} {z : Fin d → ℤ},
        realFourierCoeff (gbmKernel r_in) z + c * realFourierCoeff (gbmKernel r_out) z =
          expectedDensity (gbmKernel (d := d) r_in) -
            expectedDensity (gbmKernel (d := d) r_out) →
        gbmH d (c : ℂ) z (r_out : ℂ) = gbmH d (-1 : ℝ) z (r_in : ℂ) := by
      intro c z hz_eq; rw [gbmH_ofReal, gbmH_ofReal]; congr 1; apply mul_left_cancel₀ hpow2
      rw [hFin z, hFout z, hDin, hDout, mul_pow 2 r_in d, mul_pow 2 r_out d] at hz_eq
      linear_combination hz_eq
    rcases hfail with ⟨z, hz_eq⟩ | ⟨z, hz0, hz_eq⟩
    · have hz0 : z ≠ 0 := by
        rintro rfl; simp only [hFin 0, hFout 0, hDin, hDout, Pi.zero_apply, Int.cast_zero,
          mul_zero, Real.sinc_zero, Finset.prod_const_one, mul_one] at hz_eq
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hz_eq
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        exact absurd (by linarith : (k : ℝ) * (2 * r_out) ^ d = 0)
          (by positivity : 0 < (k : ℝ) * (2 * r_out) ^ d).ne'
      exact Set.mem_biUnion hz0 ⟨⟨⟨hr_in0, hr_in1⟩, ⟨hr_out0, hr_out1⟩⟩, Or.inl (hH_eq hz_eq)⟩
    · exact Set.mem_biUnion hz0
        ⟨⟨⟨hr_in0, hr_in1⟩, ⟨hr_out0, hr_out1⟩⟩, Or.inr (hH_eq (by linear_combination hz_eq))⟩
  refine measure_mono_null hsub ((MeasureTheory.measure_biUnion_null_iff
    (Set.to_countable _)).2 fun z hz0 ↦ ?_)
  have hcH : ∀ c : ℂ, Continuous fun r : ℝ ↦ gbmH d c z (r : ℂ) := fun c ↦
    (analyticOnNhd_gbmH d c z).continuousOn.comp_continuous Complex.continuous_ofReal
      fun _ ↦ Set.mem_univ _
  have hmS : MeasurableSet (S z) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet.inter
    ((isClosed_eq ((hcH _).comp continuous_snd) ((hcH _).comp continuous_fst)).measurableSet.union
      (isClosed_eq ((hcH _).comp continuous_snd) ((hcH _).comp continuous_fst)).measurableSet)
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hmS]
  refine Filter.Eventually.of_forall fun r_in ↦ ?_
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hz0
  let w₀ : ℂ := ((1 / (2 * (z j₀ : ℝ)) : ℝ) : ℂ)
  have hw₀ : w₀ ≠ 0 := Complex.ofReal_ne_zero.2
    (one_div_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 hj₀)))
  have hprod0 : ∏ j : Fin d, PaperLib.Complex.sinc (2 * Real.pi * w₀ * (z j : ℂ)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [show (2 * (Real.pi : ℂ) * w₀ * (z j₀ : ℂ)) = (Real.pi : ℂ) by
        dsimp [w₀]; push_cast; have hz' : (z j₀ : ℂ) ≠ 0 := Int.cast_ne_zero.2 hj₀
        field_simp [hz'],
      PaperLib.Complex.sinc_ofReal, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div,
      Complex.ofReal_zero]
  have hcntH : ∀ c : ℝ, Set.Countable {r : ℝ | gbmH d (c : ℂ) z (r : ℂ) =
      gbmH d (-1 : ℝ) z (r_in : ℂ)} := fun c ↦
    countable_gbm_level (analyticOnNhd_gbmH d c z) (by simp [gbmH, zero_pow (by omega : d ≠ 0)])
      (by rw [show gbmH d (c : ℂ) z w₀ = w₀ ^ d by simp [gbmH, hprod0]]; exact pow_ne_zero d hw₀) _
  exact measure_mono_null (fun r hr ↦ hr.2)
    (((hcntH (k - 1 : ℕ)).union (hcntH (-1))).measure_zero volume)

end Papers.arxiv_2508_00893
