module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333,
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.Defs

import Papers.arxiv_2511_08333.CoefficientLink
import Papers.arxiv_2511_08333.PowerSums
import Papers.arxiv_2511_08333.TournamentJoins

/-!
# Skew-Symmetric $\{\pm 1\}$-Matrices: Upper Bound and Lifting Lemmas

Formalization of Section 7.1 (`\label{lem:Tub}`) and the vertex-lifting and tournament-join shift
lemmas of Section 7.2 (`\label{prop:lifting_vertices_tournament}`,
`\label{lem:tournament_lift_graph_effect}`,
`\label{lem:tournament_lift_graph_for_odd_index_effect}`) of `arXiv:2511.08333v1` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».skew_tuple_eq_of_even_eq`: even-coordinate determination of tuples in
  $\mathcal{C}_e(\mathsf{T}_n)$.
- `Papers.«arxiv-2511.08333».card_charpolyModSet_skew_le`: upper bound on
  $|\mathcal{C}_e(\mathsf{T}_n)|$ for all $e \ge 2$ and $n \in \mathbb{N}$ (`\label{lem:Tub}`).
- `Papers.«arxiv-2511.08333».transitiveDigraph`,
  `Papers.«arxiv-2511.08333».isTournament_transitiveDigraph`: transitive tournament on `Fin m`.
- `Papers.«arxiv-2511.08333».charpolyModSet_skew_subset_add_two_pow`,
  `Papers.«arxiv-2511.08333».charpolyModSet_skew_subset_add_mul_two_pow`: tournament vertex-lifting
  inclusions (`\label{prop:lifting_vertices_tournament}`).
- `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_adjMatrix_one_of_loopless`,
  `Papers.«arxiv-2511.08333».walkSum_tournamentJoin_typeI_modEq`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_tournamentJoin_typeI_modEq`: walk-sum and
  characteristic-polynomial shift for type I lift tournaments
  (`\label{lem:tournament_lift_graph_effect}`).
- `Papers.«arxiv-2511.08333».walkSum_tournamentJoin_typeII_modEq`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_tournamentJoin_typeII_modEq`: walk-sum and
  characteristic-polynomial shift for type II lift tournaments on even-order tournaments
  (`\label{lem:tournament_lift_graph_for_odd_index_effect}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - `L1626-1655` (`\label{lem:Tub}`): `skew_tuple_eq_of_even_eq`, `card_charpolyModSet_skew_le`.
  - `L1661-1674` (`\label{prop:lifting_vertices_tournament}`):
    `charpolyModSet_skew_subset_add_two_pow`, `charpolyModSet_skew_subset_add_mul_two_pow`.
  - `L1679-1719` (`\label{lem:tournament_lift_graph_effect}`):
    `walkSum_tournamentJoin_typeI_modEq`, `polyTopCoeff_charpoly_tournamentJoin_typeI_modEq`.
  - `L1778-1824` (`\label{lem:tournament_lift_graph_for_odd_index_effect}`):
    `walkSum_tournamentJoin_typeII_modEq`, `polyTopCoeff_charpoly_tournamentJoin_typeII_modEq`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Private `ZMod` and modular arithmetic helpers -/

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact Finset.dvd_sum fun i hi ↦ Int.ModEq.dvd (h i hi)

private lemma two_pow_dvd_zmod_val {e k : ℕ} (hke : k ≤ e) {c : ℤ}
    (hdvd : (2 : ℤ) ^ k ∣ c) :
    2 ^ k ∣ ((c : ZMod (2 ^ e)).val) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have hmod : (((c : ZMod (2 ^ e)).val : ℤ)) ≡ c [ZMOD (2 : ℤ) ^ e] := by
    have h : (((c : ZMod (2 ^ e)).val : ℤ)) ≡ c [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    simpa using h
  have hdvd_diff : (2 : ℤ) ^ k ∣ (((c : ZMod (2 ^ e)).val : ℤ) - c) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hke) (Int.ModEq.dvd hmod.symm)
  exact_mod_cast (by simpa using dvd_add hdvd_diff hdvd :
    (2 : ℤ) ^ k ∣ ((c : ZMod (2 ^ e)).val : ℤ))

private lemma zmod_val_div_lt {e k : ℕ} (hke : k ≤ e) (z : ZMod (2 ^ e)) :
    z.val / 2 ^ k < 2 ^ (e - k) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have hpow : 2 ^ k * 2 ^ (e - k) = 2 ^ e := by rw [← pow_add]; congr 1; omega
  exact Nat.div_lt_of_lt_mul (by rw [hpow]; exact ZMod.val_lt z)

private lemma zmod_eq_of_div_two_pow_eq {e k : ℕ} (hke : k ≤ e) {c₁ c₂ : ℤ}
    (h1 : (2 : ℤ) ^ k ∣ c₁) (h2 : (2 : ℤ) ^ k ∣ c₂)
    (hdiv : (c₁ : ZMod (2 ^ e)).val / 2 ^ k = (c₂ : ZMod (2 ^ e)).val / 2 ^ k) :
    (c₁ : ZMod (2 ^ e)) = (c₂ : ZMod (2 ^ e)) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  apply ZMod.val_injective (2 ^ e)
  rw [← Nat.mul_div_cancel' (two_pow_dvd_zmod_val hke h1),
    ← Nat.mul_div_cancel' (two_pow_dvd_zmod_val hke h2), hdiv]

private lemma zmod_eq_of_modEq_and_div_eq {e k : ℕ} (hke : k ≤ e) {c₁ c₂ : ℤ}
    (hmod : c₁ ≡ c₂ [ZMOD (2 : ℤ) ^ k])
    (hdiv : (c₁ : ZMod (2 ^ e)).val / 2 ^ k = (c₂ : ZMod (2 ^ e)).val / 2 ^ k) :
    (c₁ : ZMod (2 ^ e)) = (c₂ : ZMod (2 ^ e)) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have hcast : ∀ c : ℤ, (((c : ZMod (2 ^ e)).val : ℤ)) ≡ c [ZMOD (2 : ℤ) ^ k] := fun c ↦ by
    have h1 : (((c : ZMod (2 ^ e)).val : ℤ)) ≡ c [ZMOD ((2 ^ e : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    exact (by simpa using h1 : (((c : ZMod (2 ^ e)).val : ℤ)) ≡ c [ZMOD (2 : ℤ) ^ e]).of_dvd
      (pow_dvd_pow (2 : ℤ) hke)
  have hval_mod :
      (((c₁ : ZMod (2 ^ e)).val : ℤ)) ≡ (((c₂ : ZMod (2 ^ e)).val : ℤ)) [ZMOD (2 : ℤ) ^ k] :=
    (hcast c₁).trans (hmod.trans (hcast c₂).symm)
  have hnat_mod : (c₁ : ZMod (2 ^ e)).val % 2 ^ k = (c₂ : ZMod (2 ^ e)).val % 2 ^ k := by
    rw [← Nat.ModEq, ← Int.natCast_modEq_iff]
    simpa using hval_mod
  apply ZMod.val_injective (2 ^ e)
  rw [← Nat.div_add_mod (c₁ : ZMod (2 ^ e)).val (2 ^ k),
    ← Nat.div_add_mod (c₂ : ZMod (2 ^ e)).val (2 ^ k), hdiv, hnat_mod]

private lemma modEq_of_odd_mul_modEq {a x y : ℤ} {k : ℕ} (ha : Odd a)
    (h : a * x ≡ a * y [ZMOD (2 : ℤ) ^ k]) :
    x ≡ y [ZMOD (2 : ℤ) ^ k] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [show a * y - a * x = a * (y - x) by ring] at h
  rcases ha with ⟨m, rfl⟩
  have hcop2 : IsCoprime (2 : ℤ) (2 * m + 1) := ⟨-m, 1, by ring⟩
  exact hcop2.pow_left.dvd_of_dvd_mul_left h

private lemma int_modEq_mul_two_pow {a b c : ℤ} {r s : ℕ}
    (h : a ≡ b [ZMOD (2 : ℤ) ^ s]) (hc : (2 : ℤ) ^ r ∣ c) :
    c * a ≡ c * b [ZMOD (2 : ℤ) ^ (r + s)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [pow_add, show c * b - c * a = c * (b - a) by ring]
  exact mul_dvd_mul hc h

/-! ### Upper bound on $|\mathcal{C}_e(\mathsf{T}_n)|$ (`\label{lem:Tub}`) -/

private lemma zmod_polyTopCoeff_skew_step {e n k : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℤ}
    (hM₁ : M₁ ∈ skewUnitDiagPmOneMatrices n) (hM₂ : M₂ ∈ skewUnitDiagPmOneMatrices n)
    (hstep : k = 0 ∨ k = 1 ∨ k = 2 ∨ Odd k)
    (ih : ∀ i < k,
      ((polyTopCoeff M₁.charpoly i : ℤ) : ZMod (2 ^ e)) =
        ((polyTopCoeff M₂.charpoly i : ℤ) : ZMod (2 ^ e))) :
    ((polyTopCoeff M₁.charpoly k : ℤ) : ZMod (2 ^ e)) =
      ((polyTopCoeff M₂.charpoly k : ℤ) : ZMod (2 ^ e)) := by
  have hU₁ : M₁ ∈ unitDiagPmOneMatrices n :=
    mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM₁).1
  have hU₂ : M₂ ∈ unitDiagPmOneMatrices n :=
    mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM₂).1
  rcases hstep with rfl | rfl | rfl | hkodd
  · rw [polyTopCoeff_charpoly_unitDiag_zero hU₁, polyTopCoeff_charpoly_unitDiag_zero hU₂]
  · rw [polyTopCoeff_charpoly_unitDiag_one hU₁, polyTopCoeff_charpoly_unitDiag_one hU₂]
  · rw [polyTopCoeff_charpoly_skew_two hM₁, polyTopCoeff_charpoly_skew_two hM₂]
  · have hk1 : 1 ≤ k := by rcases hkodd with ⟨s, rfl⟩; omega
    by_cases hkn : n < k
    · have hdeg1 : M₁.charpoly.natDegree < k := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hkn
      have hdeg2 : M₂.charpoly.natDegree < k := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hkn
      rw [polyTopCoeff_of_gt hdeg1, polyTopCoeff_of_gt hdeg2]
    · have hkn_le : k ∈ Icc 1 n := mem_Icc.mpr ⟨hk1, by omega⟩
      rw [polyTopCoeff_charpoly_skew_odd hM₁ hkn_le hkodd,
        polyTopCoeff_charpoly_skew_odd hM₂ hkn_le hkodd]
      push_cast
      refine congrArg Neg.neg (sum_congr rfl fun i hi ↦ ?_)
      rw [mem_range] at hi
      rw [ih i hi]

/-- Any two tuples in $\mathcal{C}_{e'}(\mathsf{T}_n)$ that agree on all even coordinates
$i \in [4, e']$ are identical across all coordinates $i \in [2, e']$. -/
theorem skew_tuple_eq_of_even_eq {e' n : ℕ} {t₁ t₂ : Icc 2 e' → ZMod (2 ^ e')}
    (ht₁ : t₁ ∈ charpolyModFinset e' (skewUnitDiagPmOneFinset n))
    (ht₂ : t₂ ∈ charpolyModFinset e' (skewUnitDiagPmOneFinset n))
    (heven : ∀ i : Icc 2 e', 4 ≤ (i : ℕ) → Even (i : ℕ) → t₁ i = t₂ i) :
    t₁ = t₂ := by
  rw [mem_charpolyModFinset] at ht₁ ht₂
  rcases ht₁ with ⟨M₁, hM₁, rfl⟩
  rcases ht₂ with ⟨M₂, hM₂, rfl⟩
  rw [mem_skewUnitDiagPmOneFinset] at hM₁ hM₂
  have hind : ∀ k : ℕ, k ≤ e' →
      ((polyTopCoeff M₁.charpoly k : ℤ) : ZMod (2 ^ e')) =
        ((polyTopCoeff M₂.charpoly k : ℤ) : ZMod (2 ^ e')) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hke
      by_cases hbase : k = 0 ∨ k = 1 ∨ k = 2 ∨ Odd k
      · exact zmod_polyTopCoeff_skew_step hM₁ hM₂ hbase fun i hi ↦ ih i hi (by omega)
      · have hkeven : Even k :=
          Nat.not_odd_iff_even.mp (fun ho ↦ hbase (Or.inr (Or.inr (Or.inr ho))))
        have hk4 : 4 ≤ k := by rcases hkeven with ⟨s, rfl⟩; omega
        have hk_mem : k ∈ Icc 2 e' := mem_Icc.mpr ⟨by omega, hke⟩
        simpa [charpolyResidueTuple_apply] using heven ⟨k, hk_mem⟩ hk4 hkeven
  ext i
  rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply]
  exact hind (i : ℕ) (mem_Icc.mp i.2).2

private lemma sum_two_mul_add_one_range (m : ℕ) :
    ∑ k ∈ range m, (2 * k + 1) = m * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

private lemma sum_filter_even_Icc_four_sub_add_one {e : ℕ} (he : 2 ≤ e) :
    ∑ i ∈ (Icc 4 e).filter Even, (e - i + 1) = (e - 1) / 2 * ((e - 2) / 2) := by
  rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hbij :
        ∑ i ∈ (Icc 4 (2 * m)).filter Even, (2 * m - i + 1) =
          ∑ k ∈ range (m - 1), (2 * k + 1) := by
      refine sum_bij (fun i _ ↦ (2 * m - i) / 2) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_filter, mem_Icc] at hi; rcases hi.2 with ⟨s, rfl⟩
        rw [mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [mem_filter, mem_Icc] at hi₁ hi₂
        rcases hi₁.2 with ⟨s₁, rfl⟩; rcases hi₂.2 with ⟨s₂, rfl⟩; omega
      · intro k hk; rw [mem_range] at hk
        refine ⟨2 * m - 2 * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
          ⟨m - k, by omega⟩⟩, by omega⟩
      · intro i hi; rw [mem_filter, mem_Icc] at hi; rcases hi.2 with ⟨s, rfl⟩; omega
    rw [hbij, sum_two_mul_add_one_range]
    rw [show (2 * m - 1) / 2 = m - 1 by omega, show (2 * m - 2) / 2 = m - 1 by omega]
  · have hm : 1 ≤ m := by omega
    have hbij :
        ∑ i ∈ (Icc 4 (2 * m + 1)).filter Even, (2 * m + 1 - i + 1) =
          2 * ∑ k ∈ range m, k := by
      rw [Finset.mul_sum, show range m = insert 0 (Icc 1 (m - 1)) by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega,
        sum_insert (by simp), mul_zero, zero_add]
      refine sum_bij (fun i _ ↦ (2 * m + 2 - i) / 2) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_filter, mem_Icc] at hi; rcases hi.2 with ⟨s, rfl⟩
        rw [mem_Icc]; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [mem_filter, mem_Icc] at hi₁ hi₂
        rcases hi₁.2 with ⟨s₁, rfl⟩; rcases hi₂.2 with ⟨s₂, rfl⟩; omega
      · intro k hk; rw [mem_Icc] at hk
        refine ⟨2 * m + 2 - 2 * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
          ⟨m + 1 - k, by omega⟩⟩, by omega⟩
      · intro i hi; rw [mem_filter, mem_Icc] at hi; rcases hi.2 with ⟨s, rfl⟩; omega
    rw [hbij, Finset.sum_range_id]
    have hdvd : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r - 1), by ring⟩
      · exact ⟨(2 * r + 1) * r, by rw [show 2 * r + 1 - 1 = 2 * r by omega]; ring⟩
    rw [Nat.mul_div_cancel' hdvd, show (2 * m + 1 - 1) / 2 = m by omega,
      show (2 * m + 1 - 2) / 2 = m - 1 by omega]

private lemma sum_filter_even_Icc_four_sub {e : ℕ} (he : 2 ≤ e) :
    ∑ i ∈ (Icc 4 e).filter Even, (e - i) = (e - 2) / 2 * ((e - 3) / 2) := by
  rcases eq_or_lt_of_le he with rfl | he3
  · rw [show Icc 4 2 = ∅ by decide]; simp
  · have heq :
        ∑ i ∈ (Icc 4 e).filter Even, (e - i) =
          ∑ i ∈ (Icc 4 (e - 1)).filter Even, (e - 1 - i + 1) := by
      rcases Nat.even_or_odd e with heven | hodd
      · have he4 : 4 ≤ e := by rcases heven with ⟨r, rfl⟩; omega
        have hfilt : (Icc 4 e).filter Even = insert e ((Icc 4 (e - 1)).filter Even) := by
          ext i; simp only [mem_filter, mem_Icc, mem_insert]
          constructor
          · rintro ⟨hi, hie⟩
            by_cases h : i = e
            · exact Or.inl h
            · exact Or.inr ⟨⟨hi.1, by omega⟩, hie⟩
          · rintro (rfl | ⟨hi, hie⟩)
            · exact ⟨⟨he4, le_rfl⟩, heven⟩
            · exact ⟨⟨hi.1, by omega⟩, hie⟩
        rw [hfilt, sum_insert (by simp; omega), Nat.sub_self, zero_add]
        exact sum_congr rfl fun i hi ↦ by rw [mem_filter, mem_Icc] at hi; omega
      · have hfilt : (Icc 4 e).filter Even = (Icc 4 (e - 1)).filter Even := by
          ext i; simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨hi, hie⟩
            refine ⟨⟨hi.1, ?_⟩, hie⟩
            by_contra hgt
            have hieq : i = e := by omega
            subst hieq
            exact (Nat.not_even_iff_odd.mpr hodd) hie
          · rintro ⟨hi, hie⟩; exact ⟨⟨hi.1, by omega⟩, hie⟩
        rw [hfilt]
        exact sum_congr rfl fun i hi ↦ by rw [mem_filter, mem_Icc] at hi; omega
    rw [heq, sum_filter_even_Icc_four_sub_add_one (by omega : 2 ≤ e - 1),
      show e - 1 - 1 = e - 2 by omega, show e - 1 - 2 = e - 3 by omega]

private theorem card_charpolyModFinset_skew_even_le {e : ℕ} (he : 2 ≤ e) (n : ℕ) :
    (charpolyModFinset e (skewUnitDiagPmOneFinset n)).card ≤
      2 ^ ((e - 1) / 2 * ((e - 2) / 2)) := by
  classical
  let I : Finset ℕ := (Icc 4 e).filter Even
  let T : Finset (I → ℕ) := Fintype.piFinset fun i : I ↦ Finset.range (2 ^ (e - (i : ℕ) + 1))
  let f : (Icc 2 e → ZMod (2 ^ e)) → (I → ℕ) :=
    fun t i ↦ (t ⟨(i : ℕ), mem_Icc.mpr ⟨by have hi := (mem_Icc.mp (mem_filter.mp i.2).1); omega,
      by have hi := (mem_Icc.mp (mem_filter.mp i.2).1); omega⟩⟩).val / 2 ^ ((i : ℕ) - 1)
  have hmap : ∀ t ∈ charpolyModFinset e (skewUnitDiagPmOneFinset n), f t ∈ T := by
    intro t _
    rw [Fintype.mem_piFinset]
    intro i
    have hi := mem_Icc.mp (mem_filter.mp i.2).1
    have hlt := zmod_val_div_lt (by omega : (i : ℕ) - 1 ≤ e)
      (t ⟨(i : ℕ), mem_Icc.mpr ⟨by omega, hi.2⟩⟩)
    rw [show e - ((i : ℕ) - 1) = e - (i : ℕ) + 1 by omega] at hlt
    exact mem_range.mpr hlt
  have hinj : Set.InjOn f (charpolyModFinset e (skewUnitDiagPmOneFinset n) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rw [mem_coe] at ht₁ ht₂
    obtain ⟨M₁, hM₁, rfl⟩ := mem_charpolyModFinset.mp ht₁
    obtain ⟨M₂, hM₂, rfl⟩ := mem_charpolyModFinset.mp ht₂
    rw [mem_skewUnitDiagPmOneFinset] at hM₁ hM₂
    have hU₁ : M₁ ∈ unitDiagPmOneMatrices n :=
      mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM₁).1
    have hU₂ : M₂ ∈ unitDiagPmOneMatrices n :=
      mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM₂).1
    refine skew_tuple_eq_of_even_eq ht₁ ht₂ fun i hi4 hieven ↦ ?_
    have hi := mem_Icc.mp i.2
    have hfi := congrFun hfeq ⟨(i : ℕ), mem_filter.mpr ⟨mem_Icc.mpr ⟨hi4, hi.2⟩, hieven⟩⟩
    dsimp [f] at hfi
    rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply] at hfi ⊢
    exact zmod_eq_of_div_two_pow_eq (by omega : (i : ℕ) - 1 ≤ e)
      (two_pow_dvd_polyTopCoeff_charpoly_unitDiag hU₁ (by omega : 1 ≤ (i : ℕ)))
      (two_pow_dvd_polyTopCoeff_charpoly_unitDiag hU₂ (by omega : 1 ≤ (i : ℕ))) hfi
  have hle := Finset.card_le_card_of_injOn f hmap hinj
  have hcardT : T.card = 2 ^ ((e - 1) / 2 * ((e - 2) / 2)) := by
    dsimp [T]
    rw [Fintype.card_piFinset, prod_congr rfl fun i _ ↦ Finset.card_range _,
      Finset.prod_coe_sort I (fun i ↦ 2 ^ (e - i + 1)), Finset.prod_pow_eq_pow_sum,
      sum_filter_even_Icc_four_sub_add_one he]
  exact hle.trans hcardT.le

private theorem card_charpolyModFinset_skew_odd_le {e : ℕ} (he : 2 ≤ e) {n : ℕ} (hn : Odd n) :
    (charpolyModFinset e (skewUnitDiagPmOneFinset n)).card ≤
      2 ^ ((e - 2) / 2 * ((e - 3) / 2)) := by
  classical
  let I : Finset ℕ := (Icc 4 e).filter Even
  let T : Finset (I → ℕ) := Fintype.piFinset fun i : I ↦ Finset.range (2 ^ (e - (i : ℕ)))
  let f : (Icc 2 e → ZMod (2 ^ e)) → (I → ℕ) :=
    fun t i ↦ (t ⟨(i : ℕ), mem_Icc.mpr ⟨by have hi := (mem_Icc.mp (mem_filter.mp i.2).1); omega,
      by have hi := (mem_Icc.mp (mem_filter.mp i.2).1); omega⟩⟩).val / 2 ^ (i : ℕ)
  have hmap : ∀ t ∈ charpolyModFinset e (skewUnitDiagPmOneFinset n), f t ∈ T := by
    intro t _
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_range.mpr (zmod_val_div_lt (mem_Icc.mp (mem_filter.mp i.2).1).2 _)
  have hinj : Set.InjOn f (charpolyModFinset e (skewUnitDiagPmOneFinset n) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rw [mem_coe, mem_charpolyModFinset] at ht₁ ht₂
    rcases ht₁ with ⟨M₁, hM₁, rfl⟩
    rcases ht₂ with ⟨M₂, hM₂, rfl⟩
    rw [mem_skewUnitDiagPmOneFinset] at hM₁ hM₂
    have hind : ∀ k : ℕ, k ≤ e →
        ((polyTopCoeff M₁.charpoly k : ℤ) : ZMod (2 ^ e)) =
          ((polyTopCoeff M₂.charpoly k : ℤ) : ZMod (2 ^ e)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hke
        by_cases hbase : k = 0 ∨ k = 1 ∨ k = 2 ∨ Odd k
        · exact zmod_polyTopCoeff_skew_step hM₁ hM₂ hbase fun i hi ↦ ih i hi (by omega)
        · have hkeven : Even k :=
            Nat.not_odd_iff_even.mp (fun ho ↦ hbase (Or.inr (Or.inr (Or.inr ho))))
          have hk4 : 4 ≤ k := by rcases hkeven with ⟨s, rfl⟩; omega
          by_cases hkn : n < k
          · have hdeg1 : M₁.charpoly.natDegree < k := by
              rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hkn
            have hdeg2 : M₂.charpoly.natDegree < k := by
              rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hkn
            rw [polyTopCoeff_of_gt hdeg1, polyTopCoeff_of_gt hdeg2]
          · have hne : n ≠ k := fun h ↦ (Nat.not_even_iff_odd.mpr hn) (h ▸ hkeven)
            have hkn1 : k + 1 ≤ n := by omega
            have hk1_le : k + 1 ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hkn1⟩
            have hk1_odd : Odd (k + 1) := by rcases hkeven with ⟨s, rfl⟩; exact ⟨s, by omega⟩
            have hm1 := polyTopCoeff_charpoly_skew_odd_modEq hM₁ hk1_le hk1_odd hn
            have hm2 := polyTopCoeff_charpoly_skew_odd_modEq hM₂ hk1_le hk1_odd hn
            rw [Nat.add_sub_cancel] at hm1 hm2
            have hsum_mod :
                (∑ i ∈ range k, ((n - i).choose (n - (k + 1)) : ℤ) *
                    polyTopCoeff M₁.charpoly i) ≡
                  ∑ i ∈ range k, ((n - i).choose (n - (k + 1)) : ℤ) *
                    polyTopCoeff M₂.charpoly i [ZMOD (2 : ℤ) ^ k] := by
              refine int_modEq_sum (range k) fun i hi ↦ ?_
              rw [mem_range] at hi
              have hzi := ih i hi (by omega)
              rw [ZMod.intCast_eq_intCast_iff] at hzi
              exact Int.ModEq.mul_left _ ((by simpa using hzi :
                polyTopCoeff M₁.charpoly i ≡ polyTopCoeff M₂.charpoly i
                  [ZMOD (2 : ℤ) ^ e]).of_dvd (pow_dvd_pow (2 : ℤ) hke))
            have hmul_mod :
                ((n - (k + 1) + 1 : ℕ) : ℤ) * polyTopCoeff M₁.charpoly k ≡
                  ((n - (k + 1) + 1 : ℕ) : ℤ) * polyTopCoeff M₂.charpoly k
                    [ZMOD (2 : ℤ) ^ k] := by
              have h1 : ((n - (k + 1) + 1 : ℕ) : ℤ) * polyTopCoeff M₁.charpoly k ≡
                  -(∑ i ∈ range k, ((n - i).choose (n - (k + 1)) : ℤ) *
                    polyTopCoeff M₁.charpoly i) [ZMOD (2 : ℤ) ^ k] := by
                simpa [add_comm, add_left_comm, add_assoc] using hm1.add_left (-∑ i ∈ range k,
                  ((n - i).choose (n - (k + 1)) : ℤ) * polyTopCoeff M₁.charpoly i)
              have h2 : ((n - (k + 1) + 1 : ℕ) : ℤ) * polyTopCoeff M₂.charpoly k ≡
                  -(∑ i ∈ range k, ((n - i).choose (n - (k + 1)) : ℤ) *
                    polyTopCoeff M₂.charpoly i) [ZMOD (2 : ℤ) ^ k] := by
                simpa [add_comm, add_left_comm, add_assoc] using hm2.add_left (-∑ i ∈ range k,
                  ((n - i).choose (n - (k + 1)) : ℤ) * polyTopCoeff M₂.charpoly i)
              exact h1.trans ((Int.ModEq.neg hsum_mod).trans h2.symm)
            have hodd_nk : Odd ((n - (k + 1) + 1 : ℕ) : ℤ) := by
              rcases hn with ⟨r, rfl⟩
              rcases hkeven with ⟨s, rfl⟩
              refine ⟨(r - s : ℕ), ?_⟩
              have hle : s + s + 1 ≤ 2 * r + 1 := hkn1
              zify [hle]; omega
            have hc_mod := modEq_of_odd_mul_modEq hodd_nk hmul_mod
            have hfk := congrFun hfeq ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk4, hke⟩, hkeven⟩⟩
            dsimp [f] at hfk
            rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply] at hfk
            exact zmod_eq_of_modEq_and_div_eq hke hc_mod hfk
    ext i
    rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply]
    exact hind (i : ℕ) (mem_Icc.mp i.2).2
  have hle := Finset.card_le_card_of_injOn f hmap hinj
  have hcardT : T.card = 2 ^ ((e - 2) / 2 * ((e - 3) / 2)) := by
    dsimp [T]
    rw [Fintype.card_piFinset, prod_congr rfl fun i _ ↦ Finset.card_range _,
      Finset.prod_coe_sort I (fun i ↦ 2 ^ (e - i)), Finset.prod_pow_eq_pow_sum,
      sum_filter_even_Icc_four_sub he]
  exact hle.trans hcardT.le

/-- Skew-symmetric upper bound (`\label{lem:Tub}`): $|\mathcal{C}_e(\mathsf{T}_n)|$ is at most
$2^{\lfloor (e - 1)/2 \rfloor \lfloor (e - 2)/2 \rfloor}$ for even $n$ and
$2^{\lfloor (e - 2)/2 \rfloor \lfloor (e - 3)/2 \rfloor}$ for odd $n$, for all $e \ge 2$ and
all $n \in \mathbb{N}$. -/
theorem card_charpolyModSet_skew_le {e : ℕ} (he : 2 ≤ e) (n : ℕ) :
    (charpolyModSet e (skewUnitDiagPmOneMatrices n)).ncard ≤
      if Even n then 2 ^ ((e - 1) / 2 * ((e - 2) / 2))
      else 2 ^ ((e - 2) / 2 * ((e - 3) / 2)) := by
  rw [ncard_charpolyModSet_skew]
  split_ifs with hn
  · exact card_charpolyModFinset_skew_even_le he n
  · exact card_charpolyModFinset_skew_odd_le he (Nat.not_even_iff_odd.mp hn)

/-! ### Transitive tournament and vertex lifting (`\label{prop:lifting_vertices_tournament}`) -/

/-- The transitive tournament on `Fin m` with arcs `i → j` for `(i : ℕ) < (j : ℕ)`. -/
def transitiveDigraph (m : ℕ) : Digraph (Fin m) where
  Adj i j := (i : ℕ) < (j : ℕ)

lemma transitiveDigraph_def (m : ℕ) :
    transitiveDigraph m = ⟨fun i j : Fin m ↦ (i : ℕ) < (j : ℕ)⟩ := by
  rfl

@[simp]
theorem transitiveDigraph_adj {m : ℕ} (i j : Fin m) :
    (transitiveDigraph m).Adj i j ↔ (i : ℕ) < (j : ℕ) := by
  rfl

/-- `transitiveDigraph m` is a tournament for every `m : ℕ`. -/
theorem isTournament_transitiveDigraph (m : ℕ) : (transitiveDigraph m).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact Nat.lt_irrefl (i : ℕ)
  · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [transitiveDigraph_adj]
    omega

private lemma isTournament_directedPathDigraph_one : (directedPathDigraph 1).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp [directedPathDigraph_adj]
  · exfalso; omega

private lemma adjMatrix_directedPathDigraph_one : (directedPathDigraph 1).adjMatrix ℤ = 0 := by
  classical
  ext u v
  fin_cases u
  fin_cases v
  simp [Digraph.adjMatrix_apply]

private lemma adjMatrix_reindex_of_equiv {U V : Type*} (e : U ≃ V) (D : Digraph U)
    (E : Digraph V) (hadj : ∀ u v : U, D.Adj u v ↔ E.Adj (e u) (e v)) :
    Matrix.reindex e e (D.adjMatrix ℤ) = E.adjMatrix ℤ := by
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply,
    Digraph.adjMatrix_apply]
  have h := hadj (e.symm u) (e.symm v)
  simp only [Equiv.apply_symm_apply] at h
  simp [h]

private noncomputable def finSuccProdEquiv (d : ℕ) (V : Type*) :
    (Fin d × V) ⊕ V ≃ Fin (d + 1) × V where
  toFun
    | .inl ⟨i, v⟩ => ⟨i.castSucc, v⟩
    | .inr v => ⟨Fin.last d, v⟩
  invFun p :=
    if h : (p.1 : ℕ) < d then .inl ⟨⟨p.1, h⟩, p.2⟩ else .inr p.2
  left_inv
    | .inl ⟨i, v⟩ => by simp [i.isLt]
    | .inr v => by simp
  right_inv p := by
    by_cases h : (p.1 : ℕ) < d
    · simp [h]
    · have hl : p.1 = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
      simp only [h, ↓reduceDIte]
      exact Prod.ext hl.symm rfl

private lemma tournamentJoin_copies_equiv {V : Type*} (d : ℕ) (D : Digraph V)
    (x y : (Fin d × V) ⊕ V) :
    (tournamentJoin (tournamentCopies d D) D).Adj x y ↔
      (tournamentCopies (d + 1) D).Adj (finSuccProdEquiv d V x) (finSuccProdEquiv d V y) := by
  rcases x with ⟨i, u⟩ | u <;> rcases y with ⟨j, v⟩ | v
  · simp only [tournamentJoin_adj_inl_inl, tournamentCopies_adj, finSuccProdEquiv,
      Equiv.coe_fn_mk, Fin.val_fin_lt.symm, Fin.val_castSucc, Fin.ext_iff]
  · simp only [finSuccProdEquiv, Equiv.coe_fn_mk, tournamentJoin_adj_inl_inr, tournamentCopies_adj,
      false_iff, not_or, not_and]
    have hi : (i : ℕ) < d := i.isLt
    refine ⟨?_, fun h _ ↦ ?_⟩
    · change ¬ ((Fin.last d : ℕ) < (i.castSucc : ℕ))
      simp [Fin.val_last, Fin.val_castSucc, Nat.not_lt.mpr hi.le]
    · have hv := congrArg Fin.val h
      simp [Fin.val_castSucc, Fin.val_last] at hv
      omega
  · simp only [finSuccProdEquiv, Equiv.coe_fn_mk, tournamentJoin_adj_inr_inl, tournamentCopies_adj,
      true_iff]
    left
    change (j.castSucc : ℕ) < (Fin.last d : ℕ)
    simp [Fin.val_castSucc, Fin.val_last, j.isLt]
  · simp [finSuccProdEquiv]

private lemma walkPoly_tournamentCopies_succ {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (D : Digraph V) (d : ℕ) :
    walkPoly (tournamentJoin (tournamentCopies m D) D) d =
      walkPoly (tournamentCopies (m + 1) D) d := by
  rw [walkPoly_def, walkPoly_def]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← adjMatrix_reindex_of_equiv (finSuccProdEquiv m V) _ _ (tournamentJoin_copies_equiv m D),
    walkSum_reindex]

private lemma polyTopCoeff_walkPoly_directedPathDigraph_one {d k : ℕ} (hk : k ≤ d) :
    polyTopCoeff (walkPoly (directedPathDigraph 1) d) k = if k ≤ 1 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [polyTopCoeff_walkPoly_zero]; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [polyTopCoeff_walkPoly (directedPathDigraph 1) hk1 hk]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [Nat.sub_self, walkSum_zero, Fintype.card_fin]; simp
    · rw [adjMatrix_directedPathDigraph_one, walkSum_zero_matrix (by omega : 1 ≤ k - 1)]
      simp [show ¬ k ≤ 1 by omega]

private lemma polyTopCoeff_walkPoly_tournamentCopies_directedPathDigraph_one
    (m d k : ℕ) (hk : k ≤ d) :
    polyTopCoeff (walkPoly (tournamentCopies m (directedPathDigraph 1)) d) k =
      (m.choose k : ℤ) := by
  induction m generalizing k with
  | zero =>
    have hwp : walkPoly (tournamentCopies 0 (directedPathDigraph 1)) d = X ^ d := by
      rw [walkPoly_def]
      have h0 : ∑ i ∈ Icc 1 d,
          C (walkSum ((tournamentCopies 0 (directedPathDigraph 1)).adjMatrix ℤ) (i - 1)) *
            X ^ (d - i) = 0 := by
        refine sum_eq_zero fun i _ ↦ ?_
        rcases eq_or_ne (i - 1) 0 with h | h
        · simp [h, walkSum_zero]
        · simp [walkSum_eq_sum]
      rw [h0, add_zero]
    rw [hwp]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [polyTopCoeff_monic_zero (monic_X_pow d)]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [polyTopCoeff_of_le (by simp [hk]), natDegree_X_pow, coeff_X_pow,
        ite_eq_right_iff.mpr (by omega), Nat.choose_zero_succ]
      simp
  | succ m ih =>
    rw [← walkPoly_tournamentCopies_succ m (directedPathDigraph 1) d,
      polyTopCoeff_walkPoly_tournamentJoin (tournamentCopies m (directedPathDigraph 1))
        (directedPathDigraph 1) hk,
      polyTopCoeff_mul_of_natDegree_add
        ((monic_walkPoly _ d).natDegree_mul (monic_walkPoly _ d)) k]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsplit : range (k + 1) = insert k (insert (k - 1) (range (k - 1))) := by
        ext j; simp only [mem_range, mem_insert]; omega
      rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp)]
      have hzero :
          ∑ j ∈ range (k - 1),
            polyTopCoeff (walkPoly (tournamentCopies m (directedPathDigraph 1)) d) j *
              polyTopCoeff (walkPoly (directedPathDigraph 1) d) (k - j) = 0 := by
        refine sum_eq_zero fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [polyTopCoeff_walkPoly_directedPathDigraph_one (by omega : k - j ≤ d),
          ite_eq_right_iff.mpr (by omega), mul_zero]
      rw [hzero, add_zero, Nat.sub_self, show k - (k - 1) = 1 by omega,
        polyTopCoeff_walkPoly_directedPathDigraph_one (Nat.zero_le d),
        polyTopCoeff_walkPoly_directedPathDigraph_one (by omega : 1 ≤ d),
        ih k hk, ih (k - 1) (by omega)]
      simp only [Nat.zero_le, ↓reduceIte, le_refl, mul_one]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Nat.succ_sub_one, Nat.choose_succ_succ, add_comm]
      push_cast; rfl

private lemma walkSum_tournamentCopies_directedPathDigraph_one (m t : ℕ) :
    walkSum ((tournamentCopies m (directedPathDigraph 1)).adjMatrix ℤ) t =
      (m.choose (t + 1) : ℤ) := by
  have h := polyTopCoeff_walkPoly_tournamentCopies_directedPathDigraph_one m (t + 1) (t + 1) le_rfl
  rwa [polyTopCoeff_walkPoly _ (by omega : 1 ≤ t + 1) le_rfl, Nat.add_sub_cancel] at h

private lemma exists_two_pow_mul_odd {j : ℕ} (hj : 1 ≤ j) :
    ∃ m q : ℕ, Odd q ∧ j = 2 ^ m * q := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | hodd
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨m, q, hq, hreq⟩ := ih r (by omega) hr1
      exact ⟨m + 1, q, hq, by rw [pow_succ', mul_assoc, ← hreq]; omega⟩
    · exact ⟨0, j, hodd, by simp⟩

private lemma succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

private lemma two_pow_dvd_choose_two_pow {e j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hke : k ≤ e) :
    (2 : ℤ) ^ (e - k + 1) ∣ ((Nat.choose (2 ^ e) j : ℕ) : ℤ) := by
  obtain ⟨m, q, hqodd, rfl⟩ := exists_two_pow_mul_odd hj
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hj)
  have hm_pow : 2 ^ m ≤ 2 ^ m * q := Nat.le_mul_of_pos_right _ hq1
  have hm_succ : m + 1 ≤ k := (succ_le_two_pow m).trans (hm_pow.trans hjk)
  have hm_le : m ≤ e := by omega
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
  have hchoose := Nat.add_one_mul_choose_eq (2 ^ e - 1) (2 ^ m * q - 1)
  have h_id : 2 ^ m * q * Nat.choose (2 ^ e) (2 ^ m * q) =
      2 ^ e * Nat.choose (2 ^ e - 1) (2 ^ m * q - 1) := by
    have h1 : 2 ^ e - 1 + 1 = 2 ^ e := Nat.sub_add_cancel h2e_pos
    have h2 : 2 ^ m * q - 1 + 1 = 2 ^ m * q := Nat.sub_add_cancel hj
    rw [h1, h2] at hchoose
    linarith
  have h2e_split : 2 ^ e = 2 ^ m * 2 ^ (e - m) := by rw [← pow_add]; congr 1; omega
  nth_rw 2 [h2e_split] at h_id
  rw [mul_assoc] at h_id
  have h_cancel : q * Nat.choose (2 ^ e) (2 ^ m * q) =
      2 ^ (e - m) * Nat.choose (2 ^ e - 1) (2 ^ m * q - 1) :=
    mul_left_cancel₀ (Nat.two_pow_pos m).ne' (by simpa [mul_assoc] using h_id)
  have hdvd_mul : 2 ^ (e - m) ∣ q * Nat.choose (2 ^ e) (2 ^ m * q) := ⟨_, h_cancel⟩
  have hcop : Nat.Coprime (2 ^ (e - m)) q := (hqodd.coprime_two_left).pow_left _
  have hdvd_nat : 2 ^ (e - m) ∣ Nat.choose (2 ^ e) (2 ^ m * q) := hcop.dvd_of_dvd_mul_left hdvd_mul
  exact_mod_cast dvd_trans (Nat.pow_dvd_pow 2 (by omega : e - k + 1 ≤ e - m)) hdvd_nat

/-- Proposition (`\label{prop:lifting_vertices_tournament}`):
$\mathcal{C}_e(\mathsf{T}_n) \subseteq \mathcal{C}_e(\mathsf{T}_{n + 2^e})$ for all
$n, e \in \mathbb{N}$. -/
theorem charpolyModSet_skew_subset_add_two_pow (n e : ℕ) :
    charpolyModSet e (skewUnitDiagPmOneMatrices n) ⊆
      charpolyModSet e (skewUnitDiagPmOneMatrices (n + 2 ^ e)) := by
  intro t ht
  rcases le_or_gt e 1 with he1 | he2
  · refine mem_charpolyModSet.mpr ⟨pmOneMatrixOfDigraph (transitiveDigraph (n + 2 ^ e)),
      pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices (isTournament_transitiveDigraph _), ?_⟩
    ext i
    have hi := mem_Icc.mp i.2
    omega
  · rw [mem_charpolyModSet] at ht
    rcases ht with ⟨M, hM, rfl⟩
    rcases exists_tournament_of_mem_skewUnitDiagPmOneMatrices hM with ⟨D, hD, rfl⟩
    let Λ := tournamentCopies (2 ^ e) (directedPathDigraph 1)
    let D' := tournamentJoin D Λ
    have hΛ : Λ.IsTournament :=
      isTournament_tournamentCopies (2 ^ e) isTournament_directedPathDigraph_one
    have hD' : D'.IsTournament := isTournament_tournamentJoin hD hΛ
    have hcard : Fintype.card (Fin n ⊕ (Fin (2 ^ e) × Fin 1)) = n + 2 ^ e := by simp
    have hmem := charpolyResidue_of_tournament_mem_charpolyModSet hD' hcard e
    convert hmem using 1
    ext i
    have hi := mem_Icc.mp i.2
    simp only [charpolyResidueTuple_apply]
    rw [ZMod.intCast_eq_intCast_iff]
    have hchar_Λ : (Λ.adjMatrix ℤ).charpoly = X ^ (2 ^ e) := by
      rw [charpoly_tournamentCopies, adjMatrix_directedPathDigraph_one, Matrix.charpoly_zero,
        Fintype.card_fin, pow_one]
    have hc : ∀ j : ℕ, polyTopCoeff (D'.adjMatrix ℤ).charpoly j =
        polyTopCoeff (D.adjMatrix ℤ).charpoly j := fun j ↦ by
      dsimp [D']
      rw [charpoly_adjMatrix_tournamentJoin, hchar_Λ]
      exact polyTopCoeff_mul_X_pow (Matrix.charpoly_monic _).ne_zero (2 ^ e) j
    have hw : ∀ j : ℕ, j ≤ (i : ℕ) - 1 →
        (2 : ℤ) ^ (e - (i : ℕ) + 1) ∣
          walkSum (D'.adjMatrix ℤ) j - walkSum (D.adjMatrix ℤ) j := fun j hj ↦ by
      dsimp [D']
      rw [walkSum_tournamentJoin_any D Λ j,
        show walkSum (D.adjMatrix ℤ) j + walkSum (Λ.adjMatrix ℤ) j +
            ∑ r ∈ Icc 1 j, walkSum (D.adjMatrix ℤ) (r - 1) * walkSum (Λ.adjMatrix ℤ) (j - r) -
          walkSum (D.adjMatrix ℤ) j =
          walkSum (Λ.adjMatrix ℤ) j +
            ∑ r ∈ Icc 1 j, walkSum (D.adjMatrix ℤ) (r - 1) * walkSum (Λ.adjMatrix ℤ) (j - r) by
        ring]
      refine dvd_add ?_ (Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_right ?_ _)
      · rw [walkSum_tournamentCopies_directedPathDigraph_one]
        exact two_pow_dvd_choose_two_pow (by omega) (by omega) hi.2
      · rw [mem_Icc] at hr
        rw [walkSum_tournamentCopies_directedPathDigraph_one]
        exact two_pow_dvd_choose_two_pow (by omega) (by omega) hi.2
    rw [polyTopCoeff_charpoly_pmOneMatrixOfDigraph D' (by omega : 1 ≤ (i : ℕ)),
      polyTopCoeff_charpoly_pmOneMatrixOfDigraph D (by omega : 1 ≤ (i : ℕ))]
    simp_rw [hc]
    refine Int.ModEq.add_left _ ?_
    rw [Int.modEq_iff_dvd, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, ← sum_sub_distrib]
    refine dvd_mul_of_dvd_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.dvd_sum fun r hr ↦ ?_
    rw [mem_Icc] at hr
    rw [show (2 : ℤ) ^ ((i : ℕ) - 1) * (polyTopCoeff (D.adjMatrix ℤ).charpoly ((i : ℕ) - r) *
          walkSum (D'.adjMatrix ℤ) (r - 1) -
        polyTopCoeff (D.adjMatrix ℤ).charpoly ((i : ℕ) - r) * walkSum (D.adjMatrix ℤ) (r - 1)) =
      polyTopCoeff (D.adjMatrix ℤ).charpoly ((i : ℕ) - r) *
        ((2 : ℤ) ^ ((i : ℕ) - 1) * (walkSum (D'.adjMatrix ℤ) (r - 1) -
          walkSum (D.adjMatrix ℤ) (r - 1))) by ring]
    have hpow : ((2 ^ e : ℕ) : ℤ) = (2 : ℤ) ^ ((i : ℕ) - 1) * (2 : ℤ) ^ (e - (i : ℕ) + 1) := by
      push_cast; rw [← pow_add]; congr 1; omega
    rw [hpow]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (hw (r - 1) (by omega))) _

/-- Iterated vertex-lifting inclusion (`\label{prop:lifting_vertices_tournament}`):
$\mathcal{C}_e(\mathsf{T}_n) \subseteq \mathcal{C}_e(\mathsf{T}_{n + q \cdot 2^e})$ for all
$n, e, q \in \mathbb{N}$. -/
theorem charpolyModSet_skew_subset_add_mul_two_pow (n e q : ℕ) :
    charpolyModSet e (skewUnitDiagPmOneMatrices n) ⊆
      charpolyModSet e (skewUnitDiagPmOneMatrices (n + q * 2 ^ e)) := by
  induction q with
  | zero => rw [zero_mul, add_zero]
  | succ q ih =>
    rw [show n + (q + 1) * 2 ^ e = (n + q * 2 ^ e) + 2 ^ e by ring]
    exact ih.trans (charpolyModSet_skew_subset_add_two_pow _ e)

/-! ### Lifting effect of type I lift tournaments (`\label{lem:tournament_lift_graph_effect}`) -/

/-- For any finite loopless digraph $D$, $\mathsf{c}_1(\mathrm{Char}_{A(D)}) = 0$. -/
theorem polyTopCoeff_charpoly_adjMatrix_one_of_loopless {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) :
    polyTopCoeff (D.adjMatrix ℤ).charpoly 1 = 0 := by
  let A := D.adjMatrix ℤ
  have hnew := intPolyPowerSum_monic_newton (Matrix.charpoly_monic A) (le_refl 1)
  have htr : intPolyPowerSum A.charpoly 1 = 0 := by
    rw [intPolyPowerSum_charpoly_eq_trace_pow, pow_one]
    change ∑ v : V, A v v = 0
    exact sum_eq_zero fun v _ ↦ Digraph.adjMatrix_apply_of_not_adj (hD.not_adj_self v)
  rw [htr, show Icc 1 (1 - 1) = ∅ by simp, sum_empty, zero_add, Nat.cast_one, one_mul] at hnew
  linarith

private lemma polyTopCoeff_mul_modEq {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic)
    {k m : ℕ} (hk : 1 ≤ k) (hdiv : ∀ j ∈ Icc 1 (k - 1), (2 : ℤ) ^ m ∣ polyTopCoeff q j) :
    polyTopCoeff (p * q) k ≡ polyTopCoeff p k + polyTopCoeff q k [ZMOD (2 : ℤ) ^ m] := by
  rw [polyTopCoeff_mul_of_natDegree_add (hp.natDegree_mul hq) k]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [show range (1 + 1) = insert 0 {1} by decide, sum_insert (by simp), sum_singleton,
      Nat.sub_zero, Nat.sub_self, polyTopCoeff_monic_zero hp, polyTopCoeff_monic_zero hq,
      one_mul, mul_one, add_comm]
  · have hrange : range (k + 1) = insert 0 (insert k (Icc 1 (k - 1))) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp; omega), sum_insert (by simp; omega),
      Nat.sub_zero, Nat.sub_self, polyTopCoeff_monic_zero hp, polyTopCoeff_monic_zero hq,
      one_mul, mul_one]
    have hmid : (2 : ℤ) ^ m ∣
        ∑ j ∈ Icc 1 (k - 1), polyTopCoeff p j * polyTopCoeff q (k - j) :=
      Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right (hdiv (k - j) (mem_Icc.mpr
        ⟨by have := (mem_Icc.mp hj).2; omega, by have := (mem_Icc.mp hj).1; omega⟩)) _
    rw [Int.modEq_iff_dvd]
    convert dvd_neg.mpr hmid using 1; ring

/-- Walk-sum congruence (`\label{lem:tournament_lift_graph_effect}`) when joining an $(e, f)$-lift
tournament $\Lambda$ of type I. -/
theorem walkSum_tournamentJoin_typeI_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (D : Digraph U) {Λ : Digraph V} {e f : ℕ}
    (hΛ : IsLiftTournamentTypeI Λ e f) {k : ℕ} (hk : k ∈ Icc 0 (e - 1)) :
    walkSum ((tournamentJoin D Λ).adjMatrix ℤ) k ≡
      walkSum (D.adjMatrix ℤ) k [ZMOD (2 : ℤ) ^ (e - k)] := by
  have hk_mem := mem_Icc.mp hk
  have h1a := (isLiftTournamentTypeI_def Λ e f).mp hΛ |>.2.2.2.1
  rw [walkSum_tournamentJoin_any D Λ k, Int.modEq_iff_dvd,
    show walkSum (D.adjMatrix ℤ) k - (walkSum (D.adjMatrix ℤ) k + walkSum (Λ.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D.adjMatrix ℤ) (i - 1) * walkSum (Λ.adjMatrix ℤ) (k - i)) =
      -(walkSum (Λ.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D.adjMatrix ℤ) (i - 1) * walkSum (Λ.adjMatrix ℤ) (k - i)) by ring]
  refine dvd_neg.mpr (dvd_add (h1a k hk) (Finset.dvd_sum fun i hi ↦ ?_))
  rw [mem_Icc] at hi
  have hki : k - i ∈ Icc 0 (e - 1) := mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  exact dvd_mul_of_dvd_right
    (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - k ≤ e - (k - i))) (h1a (k - i) hki)) _

private lemma polyTopCoeff_charpoly_adjMatrix_tournamentJoin_typeI_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (D : Digraph U) {Λ : Digraph V}
    {e f : ℕ} (hΛ : IsLiftTournamentTypeI Λ e f) {k : ℕ} (hk : k ∈ Icc 1 (e - 1)) :
    polyTopCoeff ((tournamentJoin D Λ).adjMatrix ℤ).charpoly k ≡
      polyTopCoeff (D.adjMatrix ℤ).charpoly k +
        (if k = f then (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - k)] := by
  have h1b := (isLiftTournamentTypeI_def Λ e f).mp hΛ |>.2.2.2.2
  have hk_mem := mem_Icc.mp hk
  rw [charpoly_adjMatrix_tournamentJoin]
  have hdiv : ∀ j ∈ Icc 1 (k - 1),
      (2 : ℤ) ^ (e - k) ∣ polyTopCoeff (Λ.adjMatrix ℤ).charpoly j := fun j hj ↦ by
    have hj_mem := mem_Icc.mp hj
    have hj_icc : j ∈ Icc 1 (e - 1) := mem_Icc.mpr ⟨hj_mem.1, by omega⟩
    have hsub := (h1b j hj_icc).of_dvd (pow_dvd_pow (2 : ℤ) (by omega : e - j - 1 ≤ e - j))
    have hgd : (2 : ℤ) ^ (e - j - 1) ∣ (if j = f then (2 : ℤ) ^ (e - f - 1) else 0) := by
      split_ifs with hjf
      · subst hjf; exact dvd_refl _
      · exact dvd_zero _
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - k ≤ e - j - 1))
      ((Int.ModEq.dvd_iff hsub).mpr hgd)
  exact (polyTopCoeff_mul_modEq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    hk_mem.1 hdiv).trans (Int.ModEq.add_left _ (h1b k hk))

/-- Characteristic-polynomial congruence (`\label{lem:tournament_lift_graph_effect}`) when joining
an $(e, f)$-lift tournament $\Lambda$ of type I with $f \ge 4$ even and $e > f$. -/
theorem polyTopCoeff_charpoly_tournamentJoin_typeI_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {D : Digraph U} (_hD : D.IsTournament) {Λ : Digraph V} {e f : ℕ}
    (_hf : 4 ≤ f) (hfeven : Even f) (_hef : f < e) (hΛ : IsLiftTournamentTypeI Λ e f)
    {k : ℕ} (hk : k ∈ Icc 2 (e - 1)) (hkeven : Even k) :
    polyTopCoeff (pmOneMatrixOfDigraph (tournamentJoin D Λ)).charpoly k ≡
      polyTopCoeff (pmOneMatrixOfDigraph D).charpoly k +
        (if k = f then (2 : ℤ) ^ (e - 1) else 0) [ZMOD (2 : ℤ) ^ e] := by
  have hk_mem := mem_Icc.mp hk
  have hk1 : 1 ≤ k := by omega
  let D' := tournamentJoin D Λ
  have hc : ∀ j ∈ Icc 0 (e - 1),
      polyTopCoeff (D'.adjMatrix ℤ).charpoly j ≡
        polyTopCoeff (D.adjMatrix ℤ).charpoly j +
          (if j = f then (2 : ℤ) ^ (e - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e - j)] := fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [polyTopCoeff_monic_zero (Matrix.charpoly_monic _),
        polyTopCoeff_monic_zero (Matrix.charpoly_monic _), ite_eq_right (by omega), add_zero]
    · exact polyTopCoeff_charpoly_adjMatrix_tournamentJoin_typeI_modEq D hΛ
        (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, (mem_Icc.mp hj).2⟩)
  rw [polyTopCoeff_charpoly_pmOneMatrixOfDigraph D' hk1,
    polyTopCoeff_charpoly_pmOneMatrixOfDigraph D hk1]
  have hlead :
      (-2 : ℤ) ^ k * polyTopCoeff (D'.adjMatrix ℤ).charpoly k ≡
        (-2 : ℤ) ^ k * polyTopCoeff (D.adjMatrix ℤ).charpoly k +
          (if k = f then (2 : ℤ) ^ (e - 1) else 0) [ZMOD (2 : ℤ) ^ e] := by
    have hdvd : (2 : ℤ) ^ k ∣ (-2 : ℤ) ^ k := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow]; exact dvd_mul_left _ _
    have hmul := int_modEq_mul_two_pow
      (hc k (mem_Icc.mpr ⟨by omega, hk_mem.2⟩)) hdvd
    rw [show k + (e - k) = e by omega] at hmul
    refine hmul.trans ?_
    by_cases hkf : k = f
    · subst hkf
      have heven1 : (-1 : ℤ) ^ k = 1 := by rcases hfeven with ⟨r, rfl⟩; simp
      have hexp : (-2 : ℤ) ^ k * (2 : ℤ) ^ (e - k - 1) = (2 : ℤ) ^ (e - 1) := by
        rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, heven1, one_mul, ← pow_add]
        congr 1; omega
      simp only [↓reduceIte, mul_add, hexp, Int.ModEq.refl]
    · simp [hkf]
  have hsum :
      (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
          ∑ i ∈ Icc 1 k,
            polyTopCoeff (D'.adjMatrix ℤ).charpoly (k - i) * walkSum (D'.adjMatrix ℤ) (i - 1) ≡
        (-1 : ℤ) ^ k * (2 : ℤ) ^ (k - 1) *
          ∑ i ∈ Icc 1 k,
            polyTopCoeff (D.adjMatrix ℤ).charpoly (k - i) * walkSum (D.adjMatrix ℤ) (i - 1)
          [ZMOD (2 : ℤ) ^ e] := by
    rw [Int.modEq_iff_dvd, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, ← sum_sub_distrib]
    refine dvd_mul_of_dvd_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [mem_Icc] at hi
    set c' := polyTopCoeff (D'.adjMatrix ℤ).charpoly (k - i)
    set c := polyTopCoeff (D.adjMatrix ℤ).charpoly (k - i)
    set w' := walkSum (D'.adjMatrix ℤ) (i - 1)
    set w := walkSum (D.adjMatrix ℤ) (i - 1)
    rw [show (2 : ℤ) ^ (k - 1) * (c * w - c' * w') =
        (2 : ℤ) ^ (k - 1) * (c - c') * w' + (2 : ℤ) ^ (k - 1) * c * (w - w') by ring]
    refine dvd_add ?_ ?_
    · have hc_dvd : (2 : ℤ) ^ (e - k + 1) ∣ c - c' := by
        have hci := hc (k - i) (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        rcases eq_or_lt_of_le hi.1 with rfl | hi2
        · have hne_f : k - 1 ≠ f := fun heq ↦ by
            rcases hkeven with ⟨a, ha⟩; rcases hfeven with ⟨b, hb⟩; omega
          rw [ite_eq_right hne_f, add_zero] at hci
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - k + 1 ≤ e - (k - 1)))
            (Int.ModEq.dvd hci)
        · have hdiv_sub : (2 : ℤ) ^ (e - k + 1) ∣
              (if k - i = f then (2 : ℤ) ^ (e - f - 1) else 0) := by
            split_ifs with hif
            · subst hif; exact pow_dvd_pow (2 : ℤ) (by omega : e - k + 1 ≤ e - (k - i) - 1)
            · exact dvd_zero _
          have hsub := Int.ModEq.dvd
            (hci.of_dvd (pow_dvd_pow (2 : ℤ) (by omega : e - k + 1 ≤ e - (k - i))))
          rw [show c - c' =
              ((c + (if k - i = f then (2 : ℤ) ^ (e - f - 1) else 0)) - c') -
                (if k - i = f then (2 : ℤ) ^ (e - f - 1) else 0) by ring]
          exact dvd_sub hsub hdiv_sub
      have hpow : (2 : ℤ) ^ e = (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (e - k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hc_dvd) w'
    · have hw_dvd : (2 : ℤ) ^ (e - k + 1) ∣ w - w' :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - k + 1 ≤ e - (i - 1)))
          (Int.ModEq.dvd (walkSum_tournamentJoin_typeI_modEq D hΛ
            (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)))
      have hpow : (2 : ℤ) ^ e = (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (e - k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [show (2 : ℤ) ^ (k - 1) * c * (w - w') = c * ((2 : ℤ) ^ (k - 1) * (w - w')) by ring,
        hpow]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hw_dvd) _
  convert hlead.add hsum using 1; ring

/-! ### Type II lift tournaments (`\label{lem:tournament_lift_graph_for_odd_index_effect}`) -/

/-- Walk-sum congruence (`\label{lem:tournament_lift_graph_for_odd_index_effect}`) when joining
an $e$-lift tournament $\Lambda$ of type II for indices $k$ with $k + 3 \le e$. -/
theorem walkSum_tournamentJoin_typeII_modEq {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (D : Digraph U) {Λ : Digraph V} {e : ℕ}
    (hΛ : IsLiftTournamentTypeII Λ e) {k : ℕ} (hk : k + 3 ≤ e) :
    walkSum ((tournamentJoin D Λ).adjMatrix ℤ) k ≡
      walkSum (D.adjMatrix ℤ) k [ZMOD (2 : ℤ) ^ e] := by
  have h2a := (isLiftTournamentTypeII_def Λ e).mp hΛ |>.2.2.1
  rw [walkSum_tournamentJoin_any D Λ k, Int.modEq_iff_dvd,
    show walkSum (D.adjMatrix ℤ) k - (walkSum (D.adjMatrix ℤ) k + walkSum (Λ.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D.adjMatrix ℤ) (i - 1) * walkSum (Λ.adjMatrix ℤ) (k - i)) =
      -(walkSum (Λ.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D.adjMatrix ℤ) (i - 1) * walkSum (Λ.adjMatrix ℤ) (k - i)) by ring]
  refine dvd_neg.mpr (dvd_add (h2a k hk) (Finset.dvd_sum fun i hi ↦ ?_))
  rw [mem_Icc] at hi
  exact dvd_mul_of_dvd_right (h2a (k - i) (by omega)) _

private lemma polyTopCoeff_charpoly_adjMatrix_tournamentJoin_typeII_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (D : Digraph U) {Λ : Digraph V}
    {e : ℕ} (hΛ : IsLiftTournamentTypeII Λ e) {k : ℕ} (hk : k + 2 ≤ e) :
    polyTopCoeff ((tournamentJoin D Λ).adjMatrix ℤ).charpoly k ≡
      polyTopCoeff (D.adjMatrix ℤ).charpoly k [ZMOD (2 : ℤ) ^ e] := by
  have h2c := (isLiftTournamentTypeII_def Λ e).mp hΛ |>.2.2.2.2.2
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [polyTopCoeff_monic_zero (Matrix.charpoly_monic _),
      polyTopCoeff_monic_zero (Matrix.charpoly_monic _)]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [charpoly_adjMatrix_tournamentJoin]
    have hmul := polyTopCoeff_mul_modEq (Matrix.charpoly_monic (D.adjMatrix ℤ))
      (Matrix.charpoly_monic (Λ.adjMatrix ℤ)) hk1
      fun j hj ↦ h2c j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
    refine hmul.trans ?_
    have hk_zero : polyTopCoeff (Λ.adjMatrix ℤ).charpoly k ≡ 0 [ZMOD (2 : ℤ) ^ e] :=
      Int.modEq_zero_iff_dvd.mpr (h2c k hk1 hk)
    simpa using hk_zero.add_left (polyTopCoeff (D.adjMatrix ℤ).charpoly k)

private lemma two_dvd_walkSum_zero_typeII {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (D : Digraph U) (hn : Even (Fintype.card U))
    {Λ : Digraph V} {e : ℕ} (hΛ : IsLiftTournamentTypeII Λ e) :
    (2 : ℤ) ∣ walkSum ((tournamentJoin D Λ).adjMatrix ℤ) 0 := by
  have he2 := (isLiftTournamentTypeII_def Λ e).mp hΛ |>.2.1
  have hB0 : (2 : ℤ) ∣ walkSum (Λ.adjMatrix ℤ) 0 := by
    rcases eq_or_lt_of_le he2 with rfl | he3
    · have h4 := Int.ModEq.dvd ((isLiftTournamentTypeII_def Λ 2).mp hΛ |>.2.2.2.1.symm)
      rcases h4 with ⟨s, hs⟩
      exact ⟨2 * s + 1, by linarith⟩
    · have h2a := (isLiftTournamentTypeII_def Λ e).mp hΛ |>.2.2.1
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e)) (h2a 0 (by omega))
  rw [walkSum_zero, Fintype.card_sum, Nat.cast_add]
  have hU0 : (2 : ℤ) ∣ (Fintype.card U : ℤ) := even_iff_two_dvd.mp (by exact_mod_cast hn)
  have hB0' : (2 : ℤ) ∣ (Fintype.card V : ℤ) := by simpa [walkSum_zero] using hB0
  exact dvd_add hU0 hB0'

/-- Characteristic-polynomial congruence (`\label{lem:tournament_lift_graph_for_odd_index_effect}`)
when joining an $e$-lift tournament $\Lambda$ of type II ($e$ even) onto an even-order tournament
$D$. -/
theorem polyTopCoeff_charpoly_tournamentJoin_typeII_modEq {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {D : Digraph U} (hD : D.IsTournament) (hn : Even (Fintype.card U))
    {Λ : Digraph V} {e : ℕ} (heven : Even e) (hΛ : IsLiftTournamentTypeII Λ e)
    {k : ℕ} (hk : k ∈ Icc 2 e) (hkeven : Even k) :
    polyTopCoeff (pmOneMatrixOfDigraph (tournamentJoin D Λ)).charpoly k ≡
      polyTopCoeff (pmOneMatrixOfDigraph D).charpoly k +
        (if k = e then (2 : ℤ) ^ (e - 1) else 0) [ZMOD (2 : ℤ) ^ e] := by
  have hk_mem := mem_Icc.mp hk
  have he2 : 2 ≤ e := (isLiftTournamentTypeII_def Λ e).mp hΛ |>.2.1
  have hΛT : Λ.IsTournament := (isLiftTournamentTypeII_def Λ e).mp hΛ |>.1
  let D' := tournamentJoin D Λ
  have hD'L : D'.IsLoopless := (isTournament_tournamentJoin hD hΛT).isLoopless
  have hDL : D.IsLoopless := hD.isLoopless
  rcases eq_or_lt_of_le hk_mem.2 with rfl | hk_lt
  · rw [ite_eq_left rfl, polyTopCoeff_charpoly_pmOneMatrixOfDigraph D' (by omega : 1 ≤ k),
      polyTopCoeff_charpoly_pmOneMatrixOfDigraph D (by omega : 1 ≤ k)]
    have hlead1 : (-2 : ℤ) ^ k * polyTopCoeff (D'.adjMatrix ℤ).charpoly k ≡ 0
        [ZMOD (2 : ℤ) ^ k] := by
      rw [Int.modEq_zero_iff_dvd, show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hlead2 : (-2 : ℤ) ^ k * polyTopCoeff (D.adjMatrix ℤ).charpoly k ≡ 0
        [ZMOD (2 : ℤ) ^ k] := by
      rw [Int.modEq_zero_iff_dvd, show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hpre_mod :
        (∑ i ∈ Icc 1 (k - 1),
            polyTopCoeff (D'.adjMatrix ℤ).charpoly (k - i) * walkSum (D'.adjMatrix ℤ) (i - 1)) ≡
          ∑ i ∈ Icc 1 (k - 1),
            polyTopCoeff (D.adjMatrix ℤ).charpoly (k - i) * walkSum (D.adjMatrix ℤ) (i - 1)
          [ZMOD 2] := by
      refine int_modEq_sum (Icc 1 (k - 1)) fun i hi ↦ ?_
      rw [mem_Icc] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · have hw1 : (2 : ℤ) ∣ walkSum (D'.adjMatrix ℤ) 0 := two_dvd_walkSum_zero_typeII D hn hΛ
        have hw2 : (2 : ℤ) ∣ walkSum (D.adjMatrix ℤ) 0 := by
          rw [walkSum_zero]; exact even_iff_two_dvd.mp (by exact_mod_cast hn)
        have h1 : polyTopCoeff (D'.adjMatrix ℤ).charpoly (k - 1) * walkSum (D'.adjMatrix ℤ) 0 ≡
            0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw1 _)
        have h2 : polyTopCoeff (D.adjMatrix ℤ).charpoly (k - 1) * walkSum (D.adjMatrix ℤ) 0 ≡
            0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw2 _)
        exact h1.trans h2.symm
      · rcases eq_or_lt_of_le hi.2 with hiek | hilt
        · rw [hiek, show k - (k - 1) = 1 by omega]
          simp [polyTopCoeff_charpoly_adjMatrix_one_of_loopless hD'L,
            polyTopCoeff_charpoly_adjMatrix_one_of_loopless hDL]
        · have hc_i := (polyTopCoeff_charpoly_adjMatrix_tournamentJoin_typeII_modEq D hΛ
            (by omega : (k - i) + 2 ≤ k)).of_dvd (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ k))
          have hw_i := (walkSum_tournamentJoin_typeII_modEq D hΛ
            (by omega : (i - 1) + 3 ≤ k)).of_dvd (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ k))
          simpa using hc_i.mul hw_i
    have hlast_mod : walkSum (D'.adjMatrix ℤ) (k - 1) ≡ walkSum (D.adjMatrix ℤ) (k - 1) + 1
        [ZMOD 2] := by
      have h2a := (isLiftTournamentTypeII_def Λ k).mp hΛ |>.2.2.1
      have h2b1 := (isLiftTournamentTypeII_def Λ k).mp hΛ |>.2.2.2.1
      have h2b2 := (isLiftTournamentTypeII_def Λ k).mp hΛ |>.2.2.2.2.1
      dsimp [D']
      rw [walkSum_tournamentJoin_any D Λ (k - 1)]
      have hsum_dvd : (2 : ℤ) ∣
          ∑ r ∈ Icc 1 (k - 1),
            walkSum (D.adjMatrix ℤ) (r - 1) * walkSum (Λ.adjMatrix ℤ) (k - 1 - r) := by
        refine Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_right ?_ _
        rw [mem_Icc] at hr
        by_cases hlt : k - 1 - r + 3 ≤ k
        · exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ k)) (h2a _ hlt)
        · rw [show k - 1 - r = k - 2 by omega]
          rcases Int.ModEq.dvd h2b1.symm with ⟨s, hs⟩
          exact ⟨2 * s + 1, by linarith⟩
      rw [show walkSum (D.adjMatrix ℤ) (k - 1) + walkSum (Λ.adjMatrix ℤ) (k - 1) +
            ∑ r ∈ Icc 1 (k - 1),
              walkSum (D.adjMatrix ℤ) (r - 1) * walkSum (Λ.adjMatrix ℤ) (k - 1 - r) =
          (walkSum (D.adjMatrix ℤ) (k - 1) + walkSum (Λ.adjMatrix ℤ) (k - 1)) +
            ∑ r ∈ Icc 1 (k - 1),
              walkSum (D.adjMatrix ℤ) (r - 1) * walkSum (Λ.adjMatrix ℤ) (k - 1 - r) by ring]
      exact (Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr hsum_dvd)).trans
        (by simpa [add_zero] using Int.ModEq.add_left (walkSum (D.adjMatrix ℤ) (k - 1)) h2b2)
    have hsum2_mod :
        (∑ i ∈ Icc 1 k,
            polyTopCoeff (D'.adjMatrix ℤ).charpoly (k - i) * walkSum (D'.adjMatrix ℤ) (i - 1)) ≡
          (∑ i ∈ Icc 1 k,
              polyTopCoeff (D.adjMatrix ℤ).charpoly (k - i) * walkSum (D.adjMatrix ℤ) (i - 1)) +
            1 [ZMOD 2] := by
      rw [hIcc, sum_insert (by simp; omega), sum_insert (by simp; omega), Nat.sub_self,
        polyTopCoeff_monic_zero (Matrix.charpoly_monic _),
        polyTopCoeff_monic_zero (Matrix.charpoly_monic _), one_mul, one_mul]
      convert hlast_mod.add hpre_mod using 1; ring
    have heven1 : (-1 : ℤ) ^ k = 1 := by rcases heven with ⟨r, rfl⟩; simp
    have hmul_sum := int_modEq_mul_two_pow (r := k - 1) (s := 1) (c := (2 : ℤ) ^ (k - 1))
      (by simpa using hsum2_mod) (dvd_refl _)
    rw [show (k - 1) + 1 = k by omega, mul_add, mul_one] at hmul_sum
    have hcomb := hlead1.add hmul_sum
    rw [← add_assoc] at hcomb
    have hcomb2 := (hlead2.symm.add_right ((2 : ℤ) ^ (k - 1) *
        ∑ i ∈ Icc 1 k,
          polyTopCoeff (D.adjMatrix ℤ).charpoly (k - i) *
            walkSum (D.adjMatrix ℤ) (i - 1))).add_right ((2 : ℤ) ^ (k - 1))
    simpa [heven1, mul_assoc, add_assoc] using hcomb.trans hcomb2
  · have hne : k ≠ e := by omega
    have hk_sub : k ≤ e - 2 := by
      rcases heven with ⟨a, ha⟩; rcases hkeven with ⟨b, hb⟩; omega
    rw [ite_eq_right hne, add_zero,
      polyTopCoeff_charpoly_pmOneMatrixOfDigraph D' (by omega : 1 ≤ k),
      polyTopCoeff_charpoly_pmOneMatrixOfDigraph D (by omega : 1 ≤ k)]
    have hlead := (polyTopCoeff_charpoly_adjMatrix_tournamentJoin_typeII_modEq D hΛ
      (by omega : k + 2 ≤ e)).mul_left ((-2 : ℤ) ^ k)
    have hsum :
        (∑ i ∈ Icc 1 k,
            polyTopCoeff (D'.adjMatrix ℤ).charpoly (k - i) * walkSum (D'.adjMatrix ℤ) (i - 1)) ≡
          ∑ i ∈ Icc 1 k,
            polyTopCoeff (D.adjMatrix ℤ).charpoly (k - i) * walkSum (D.adjMatrix ℤ) (i - 1)
          [ZMOD (2 : ℤ) ^ e] := by
      refine int_modEq_sum (Icc 1 k) fun i hi ↦ ?_
      rw [mem_Icc] at hi
      exact (polyTopCoeff_charpoly_adjMatrix_tournamentJoin_typeII_modEq D hΛ
        (by omega : (k - i) + 2 ≤ e)).mul
        (walkSum_tournamentJoin_typeII_modEq D hΛ (by omega : (i - 1) + 3 ≤ e))
    exact hlead.add (hsum.mul_left _)

end Papers.arxiv_2511_08333
