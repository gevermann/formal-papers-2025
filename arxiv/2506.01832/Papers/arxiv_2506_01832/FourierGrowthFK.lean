module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.SmallBiasTools
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-`k` Fourier growth (LPV22/RSV13) and Forbes–Kelley restriction bounds

This module proves the Fourier `L₁` growth bound for spill-free `(ℓ, w, 0)`-block products over an
arbitrary finite group `G` of order `m` (Lee–Pyne–Vadhan 2022 / Reingold–Steinke–Vadhan 2013), and
uses it to prove Forbes–Kelley's Lemma 7.2, Lemma `lem:sbpnfp` (Section 5), and Lemma `lem:FK`
(Section 2) of Chin Ho Lee and Emanuele Viola, *Pseudorandom bits for non-commutative programs*
(`arXiv:2506.01832`):

* `potentialPhi` (`Φ(v) = ∑_{a, b ∈ G} |v a - v b|`), `potentialPhi_drop_bijection`, and
  `block_fourier_l1_le_potentialPhi_drop`: the exact threshold-decomposition potential drop bound.
* `lpv_fourier_l1_bound`: for any spill-free `(ℓ, w, 0)`-block product `B` over `G` (`|G| = m`)
  and `k ≥ 1`, `∑_{|S| = k} ‖F̂(S) v‖₁ ≤ (2 m² max 1 w)^k · Φ(v)`, independent of `ℓ` and `n`.
* `forbes_kelley_block_product`: the master Forbes–Kelley error bound for `D ⊕ (T ∧ U)` on any
  `(ℓ, w, 0)`-block product (repairing the typos in the displayed bound of Section 5:
  `(1 - p)^{k/2}` instead of `(1 - 2p)^{k/2}` and removing the stray unbound `√γ`).
* `lem_sbpnfp` (`lem:sbpnfp`) and `lem_FK` (`lem:FK`): explicit generators `(D, T)` fooling
  `(ℓ, w, 0)`-block products under `D ⊕ (T ∧ U)`, and `γ`-biased + `N_p` fooling any-order group
  programs.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Potential function `Φ(v) = ∑_{a, b ∈ G} |v a - v b|` and exact potential drop -/

/-- The pairwise variation potential `Φ(v) = ∑_{a, b ∈ G} |v a - v b|` on `G → ℝ`. -/
@[expose] def potentialPhi {G : Type*} [Fintype G] (v : G → ℝ) : ℝ :=
  ∑ a : G, ∑ b : G, |v a - v b|

/-- `Φ(v) ≥ 0`. -/
theorem potentialPhi_nonneg {G : Type*} [Fintype G] (v : G → ℝ) : 0 ≤ potentialPhi v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `Φ(v)` is invariant under adding a constant. -/
theorem potentialPhi_add_const {G : Type*} [Fintype G] (v : G → ℝ) (c : ℝ) :
    potentialPhi (fun a => v a + c) = potentialPhi v := by
  simp [potentialPhi]

/-- `Φ` is positively homogeneous. -/
theorem potentialPhi_smul {G : Type*} [Fintype G] (c : ℝ) (hc : 0 ≤ c) (v : G → ℝ) :
    potentialPhi (fun a => c * v a) = c * potentialPhi v := by
  simp only [potentialPhi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]

/-- `Φ` is subadditive. -/
theorem potentialPhi_add_le {G : Type*} [Fintype G] (v w : G → ℝ) :
    potentialPhi (fun a => v a + w a) ≤ potentialPhi v + potentialPhi w := by
  simp only [potentialPhi, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h : (v a + w a) - (v b + w b) = (v a - v b) + (w a - w b) := by ring
  rw [h]
  exact abs_add_le _ _

/-- `Φ` is subadditive over finite sums. -/
theorem potentialPhi_sum_le {G ι : Type*} [Fintype G] (s : Finset ι) (f : ι → G → ℝ) :
    potentialPhi (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, potentialPhi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [potentialPhi]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (potentialPhi_add_le _ _).trans (add_le_add le_rfl ih)

/-- `Φ` is invariant under precomposition by a bijection. -/
theorem potentialPhi_comp_equiv {G : Type*} [Fintype G] (e : G ≃ G) (v : G → ℝ) :
    potentialPhi (fun a => v (e a)) = potentialPhi v := by
  simp only [potentialPhi]
  trans ∑ a : G, ∑ x₁ : G, |v a - v (e x₁)|
  · exact Equiv.sum_comp e (fun a => ∑ x₁ : G, |v a - v (e x₁)|)
  · exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp e (fun b => |v a - v b|)

/-- `Φ(v) ≤ 2 |G| ∑_a |v a|`. -/
theorem potentialPhi_le_two_card_mul_l1 {G : Type*} [Fintype G] (v : G → ℝ) :
    potentialPhi v ≤ 2 * (Fintype.card G : ℝ) * ∑ a : G, |v a| := by
  calc potentialPhi v
      ≤ ∑ a : G, ∑ b : G, (|v a| + |v b|) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => abs_sub _ _
    _ = (∑ a : G, ∑ _b : G, |v a|) + (∑ _a : G, ∑ b : G, |v b|) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * (Fintype.card G : ℝ) * ∑ a : G, |v a| := by
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Exact potential drop identity on `{0, 1}`-valued functions under averaging with a bijection `e`:
if `w : G → ℝ` takes values in `{0, 1}` and `w'(a) = (1 - q) w(a) + q w(e a)` with `q ∈ [0, 1]`,
then `2 * min q (1 - q) * ∑_a |w a - w (e a)| ≤ Φ(w) - Φ(w')`. -/
private theorem potentialPhi_drop_bool {G : Type*} [Fintype G]
    (e : G ≃ G) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w : G → ℝ) (hw : ∀ a, w a = 0 ∨ w a = 1) :
    2 * min q (1 - q) * (∑ a : G, |w a - w (e a)|) ≤
      potentialPhi w - potentialPhi (fun a => (1 - q) * w a + q * w (e a)) := by
  classical
  let A : Finset G := Finset.univ.filter fun a => w a = 1
  let B11 : Finset G := A.filter fun a => e a ∈ A
  let B10 : Finset G := A.filter fun a => e a ∉ A
  let B01 : Finset G := (Finset.univ.filter fun a => a ∉ A).filter fun a => e a ∈ A
  let B00 : Finset G := (Finset.univ.filter fun a => a ∉ A).filter fun a => e a ∉ A
  have hw_eq : ∀ a : G, w a = if a ∈ A then 1 else 0 := by
    intro a
    by_cases ha : a ∈ A
    · simpa [A, ha] using (Finset.mem_filter.mp ha).2
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hna : a ∉ A := by simp [A, ha]
      simp only [hna, ↓reduceIte]
      exact (hw a).resolve_right ha
  -- Bijection between `B10` and `B01`: `|B10| = |B01|`
  have hcard_eq : B10.card = B01.card := by
    have h1 : B11.card + B10.card = A.card := by
      simpa [B11, B10] using Finset.card_filter_add_card_filter_not (s := A) (p := fun a => e a ∈ A)
    have h2 : B11.card + B01.card = A.card := by
      have hpre : (Finset.univ.filter fun a : G => e a ∈ A).card = A.card := by
        refine Finset.card_bij (fun a _ => e a) (fun a ha => (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h => e.injective h)
          (fun b hb => ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
            by simp⟩)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun a : G => e a ∈ A) (p := fun a => a ∈ A)
      have hleft : (Finset.univ.filter fun a : G => e a ∈ A).filter (fun a => a ∈ A) = B11 := by
        ext a; simp [B11, and_comm]
      have hright : (Finset.univ.filter fun a : G => e a ∈ A).filter (fun a => a ∉ A) = B01 := by
        ext a; simp [B01, and_comm]
      rw [hleft, hright, hpre] at hsplit
      exact hsplit
    omega
  set n11 : ℝ := (B11.card : ℝ)
  set n10 : ℝ := (B10.card : ℝ)
  set n00 : ℝ := (B00.card : ℝ)
  have h01 : (B01.card : ℝ) = n10 := by dsimp [n10]; exact_mod_cast hcard_eq.symm
  -- Partition `Finset.univ` into `B11, B10, B01, B00`
  let tag (a : G) : Fin 4 :=
    if a ∈ A then (if e a ∈ A then 0 else 1) else (if e a ∈ A then 2 else 3)
  let valW (t : Fin 4) : ℝ := match t with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0
  let valW' (t : Fin 4) : ℝ := match t with | 0 => 1 | 1 => 1 - q | 2 => q | 3 => 0
  let cnt (t : Fin 4) : ℝ := match t with | 0 => n11 | 1 => n10 | 2 => n10 | 3 => n00
  have hcnt : ∀ t : Fin 4, ((Finset.univ.filter fun a : G => tag a = t).card : ℝ) = cnt t := by
    intro t
    fin_cases t
    · change ((Finset.univ.filter fun a : G => tag a = 0).card : ℝ) = cnt 0
      have : (Finset.univ.filter fun a : G => tag a = 0) = B11 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tag, B11]
        by_cases ha : a ∈ A <;> by_cases hea : e a ∈ A <;> simp [ha, hea]
      rw [this]
    · change ((Finset.univ.filter fun a : G => tag a = 1).card : ℝ) = cnt 1
      have : (Finset.univ.filter fun a : G => tag a = 1) = B10 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tag, B10]
        by_cases ha : a ∈ A <;> by_cases hea : e a ∈ A <;> simp [ha, hea]
      rw [this]
    · change ((Finset.univ.filter fun a : G => tag a = 2).card : ℝ) = cnt 2
      have : (Finset.univ.filter fun a : G => tag a = 2) = B01 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tag, B01]
        by_cases ha : a ∈ A <;> by_cases hea : e a ∈ A <;> simp [ha, hea]
      rw [this, h01]
    · change ((Finset.univ.filter fun a : G => tag a = 3).card : ℝ) = cnt 3
      have : (Finset.univ.filter fun a : G => tag a = 3) = B00 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tag, B00]
        by_cases ha : a ∈ A <;> by_cases hea : e a ∈ A <;> simp [ha, hea]
      rw [this]
  have hw_tag : ∀ a : G, w a = valW (tag a) := by
    intro a; rw [hw_eq a]; dsimp [tag, valW]
    by_cases ha : a ∈ A <;> by_cases hea : e a ∈ A <;> simp [ha, hea]
  have hw'_tag : ∀ a : G, (1 - q) * w a + q * w (e a) = valW' (tag a) := by
    intro a; rw [hw_eq a, hw_eq (e a)]; dsimp [tag, valW']
    by_cases ha : a ∈ A <;> by_cases hea : e a ∈ A <;> simp [ha, hea]
  -- Rewrite any double sum depending only on `(tag a, tag b)` over `Fin 4 × Fin 4`
  have hdouble : ∀ F : Fin 4 → Fin 4 → ℝ,
      ∑ a : G, ∑ b : G, F (tag a) (tag b) =
        ∑ t₁ : Fin 4, ∑ t₂ : Fin 4, cnt t₁ * cnt t₂ * F t₁ t₂ := by
    intro F
    have hinner : ∀ a : G, ∑ b : G, F (tag a) (tag b) = ∑ t₂ : Fin 4, cnt t₂ * F (tag a) t₂ := by
      intro a
      rw [← Finset.sum_fiberwise_of_maps_to (g := tag) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      have hc : ∀ b ∈ Finset.univ.filter (fun b : G => tag b = t₂),
          F (tag a) (tag b) = F (tag a) t₂ :=
        fun b hb => by rw [(Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcnt t₂]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have houter : ∀ t₂ : Fin 4, ∑ a : G, cnt t₂ * F (tag a) t₂ =
        ∑ t₁ : Fin 4, cnt t₁ * cnt t₂ * F t₁ t₂ := by
      intro t₂
      rw [← Finset.sum_fiberwise_of_maps_to (g := tag) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      have hc : ∀ a ∈ Finset.univ.filter (fun a : G => tag a = t₁),
          cnt t₂ * F (tag a) t₂ = cnt t₂ * F t₁ t₂ :=
        fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcnt t₁]
      ring
    simp_rw [houter]
    rw [Finset.sum_comm]
  -- Compute `Φ(w)` and `Φ(w')` explicitly via `Fin.sum_univ_four`
  have hPhi_w : potentialPhi w = 2 * (n11 + n10) * (n10 + n00) := by
    simp only [potentialPhi, hw_tag]
    rw [hdouble (fun t₁ t₂ => |valW t₁ - valW t₂|)]
    simp [Fin.sum_univ_four, valW, cnt]
    ring
  have hPhi_w' : potentialPhi (fun a => (1 - q) * w a + q * w (e a)) =
      2 * (n11 + n10) * (n10 + n00) - 2 * n10 ^ 2 + 2 * n10 ^ 2 * |1 - 2 * q| := by
    simp only [potentialPhi, hw'_tag]
    rw [hdouble (fun t₁ t₂ => |valW' t₁ - valW' t₂|)]
    have h1q : 0 ≤ 1 - q := by linarith
    have habs_q : |q| = q := abs_of_nonneg hq0
    have habs_1q : |1 - q| = 1 - q := abs_of_nonneg h1q
    have habs_negq : |-q| = q := by rw [abs_neg, habs_q]
    have habs_neg1q : |-(1 - q)| = 1 - q := by rw [abs_neg, habs_1q]
    have habs_q1 : |q - 1| = 1 - q := by rw [← abs_neg, neg_sub]; exact habs_1q
    have habs_12q : |q - (1 - q)| = |1 - 2 * q| := by
      rw [← abs_neg]; congr 1; ring
    have habs_1q_q : |1 - q - q| = |1 - 2 * q| := by congr 1; ring
    have habs_1_1q : |1 - (1 - q)| = q := by
      have : (1 : ℝ) - (1 - q) = q := by ring
      rw [this, habs_q]
    have habs_1q_1 : |1 - q - 1| = q := by
      have : (1 : ℝ) - q - 1 = -q := by ring
      rw [this, habs_negq]
    simp only [Fin.sum_univ_four, valW', cnt, sub_self, abs_zero, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub, abs_one, abs_neg, mul_one, habs_q, habs_1q, habs_q1, habs_12q,
      habs_1q_q, habs_1_1q, habs_1q_1]
    ring
  -- Compute `∑ a, |w a - w (e a)| = 2 * n10`
  have hdiff : ∑ a : G, |w a - w (e a)| = 2 * n10 := by
    have hsingle : ∀ a : G, |w a - w (e a)| = if tag a = 1 ∨ tag a = 2 then 1 else 0 := by
      intro a
      rw [hw_eq a, hw_eq (e a)]
      dsimp [tag]
      by_cases ha : a ∈ A <;> by_cases hea : e a ∈ A <;> simp [ha, hea]
    simp_rw [hsingle]
    rw [← Finset.sum_fiberwise_of_maps_to (g := tag) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hterm : ∀ t : Fin 4,
        ∑ a ∈ Finset.univ.filter (fun a : G => tag a = t),
          (if tag a = 1 ∨ tag a = 2 then (1 : ℝ) else 0) =
        cnt t * (if t = 1 ∨ t = 2 then 1 else 0) := by
      intro t
      have hc : ∀ a ∈ Finset.univ.filter (fun a : G => tag a = t),
          (if tag a = 1 ∨ tag a = 2 then (1 : ℝ) else 0) = if t = 1 ∨ t = 2 then 1 else 0 :=
        fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hcnt t]
    simp_rw [hterm]
    simp [Fin.sum_univ_four, cnt]
    ring
  -- Finish: `1 - |1 - 2q| = 2 * min q (1 - q)` and `n10 ≤ n10 ^ 2` (since `n10 : ℕ`)
  rw [hPhi_w, hPhi_w', hdiff]
  have hmin_eq : 1 - |1 - 2 * q| = 2 * min q (1 - q) := by
    rcases le_total q (1 - q) with hle | hle
    · rw [min_eq_left hle, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right hle, abs_of_nonpos (by linarith)]; ring
  have hn10_sq : n10 ≤ n10 ^ 2 := by
    have hnat : B10.card ≤ B10.card ^ 2 := by
      rw [sq]; exact Nat.le_mul_self B10.card
    dsimp [n10]; exact_mod_cast hnat
  have hmin0 : 0 ≤ min q (1 - q) := le_min hq0 (by linarith)
  have hrhs : 2 * (n11 + n10) * (n10 + n00) -
      (2 * (n11 + n10) * (n10 + n00) - 2 * n10 ^ 2 + 2 * n10 ^ 2 * |1 - 2 * q|) =
      4 * n10 ^ 2 * min q (1 - q) := by
    nlinarith [hmin_eq]
  rw [hrhs]
  nlinarith

/-- **Exact Potential Drop Lemma** for arbitrary `v : G → ℝ` and any bijection `e : G ≃ G`:
for `q ∈ [0, 1]`, `2 * min q (1 - q) * ∑_a |v a - v (e a)| ≤ Φ(v) - Φ((1 - q) v + q (v ∘ e))`. -/
theorem potentialPhi_drop_bijection {G : Type*} [Fintype G]
    (e : G ≃ G) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : G → ℝ) :
    2 * min q (1 - q) * (∑ a : G, |v a - v (e a)|) ≤
      potentialPhi v - potentialPhi (fun a => (1 - q) * v a + q * v (e a)) := by
  classical
  by_cases hG : IsEmpty G
  · simp [potentialPhi]
  · rw [not_isEmpty_iff] at hG
    let vals : Finset ℝ := Finset.univ.image v
    have hvals_ne : vals.Nonempty := Finset.univ_nonempty.image v
    let L : List ℝ := vals.sort (· ≤ ·)
    have hL_len : 0 < L.length := by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hvals_ne
    have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort vals (· ≤ ·)
    let r : ℕ := L.length - 1
    let y : Fin (r + 1) → ℝ := fun i => L[i.1]'(by omega)
    have hy_mono : Monotone y := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hL_sorted i.1 j.1 (by omega) (by omega) hlt
    have hv_mem : ∀ a : G, ∃ i : Fin (r + 1), v a = y i := by
      intro a
      have hmem : v a ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem v (Finset.mem_univ a))
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, by omega⟩, hval.symm⟩
    -- Threshold decomposition: `v a = y 0 + ∑_{s : Fin r} (y (s+1) - y s) * w s a`
    let lam (s : Fin r) : ℝ := y s.succ - y s.castSucc
    have hlam_nonneg : ∀ s : Fin r, 0 ≤ lam s := fun s =>
      sub_nonneg.mpr (hy_mono (Fin.le_of_lt Fin.castSucc_lt_succ))
    let w (s : Fin r) (a : G) : ℝ := if y s.succ ≤ v a then 1 else 0
    have hw_bool : ∀ s a, w s a = 0 ∨ w s a = 1 := fun s a => by
      dsimp [w]; split_ifs <;> simp
    have hv_decomp : ∀ a : G, v a = y 0 + ∑ s : Fin r, lam s * w s a := by
      intro a
      obtain ⟨k, hk⟩ := hv_mem a
      rw [hk]
      -- Show `y k = y 0 + ∑ s : Fin r, (y (s+1) - y s) * (if y (s+1) ≤ y k then 1 else 0)`
      have hterm : ∀ s : Fin r,
          lam s * (if y s.succ ≤ y k then (1 : ℝ) else 0) =
            if s.1 < k.1 then y s.succ - y s.castSucc else 0 := by
        intro s
        by_cases hlt : s.1 < k.1
        · have hle : y s.succ ≤ y k := hy_mono (by exact Fin.mk_le_mk.mpr (by omega))
          simp [lam, hlt, hle]
        · by_cases heq : y s.succ ≤ y k
          · have hge : y k ≤ y s.castSucc := hy_mono (by exact Fin.mk_le_mk.mpr (by omega))
            have hle' : y s.castSucc ≤ y s.succ := hy_mono (Fin.le_of_lt Fin.castSucc_lt_succ)
            have hys : y s.succ = y s.castSucc := le_antisymm (heq.trans hge) hle'
            simp [lam, hlt, hys]
          · simp [hlt, heq]
      simp_rw [w, hk, hterm]
      -- Telescope `y 0 + ∑_{s < k} (y (s+1) - y s) = y k`
      have htele : ∀ j : ℕ, (hj : j ≤ r) →
          y 0 + ∑ s : Fin r, (if s.1 < j then y s.succ - y s.castSucc else 0) =
            y ⟨j, by omega⟩ := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have hj' : j ≤ r := by omega
          have hsplit :
              (∑ s : Fin r, if s.1 < j + 1 then y s.succ - y s.castSucc else 0) =
                (∑ s : Fin r, if s.1 < j then y s.succ - y s.castSucc else 0) +
                  (y ⟨j + 1, by omega⟩ - y ⟨j, by omega⟩) := by
            have hpt : ∀ s : Fin r,
                (if s.1 < j + 1 then y s.succ - y s.castSucc else 0) =
                  (if s.1 < j then y s.succ - y s.castSucc else 0) +
                    (if s.1 = j then y s.succ - y s.castSucc else 0) := by
              intro s
              by_cases h1 : s.1 < j
              · have h2 : s.1 < j + 1 := by omega
                have h3 : s.1 ≠ j := by omega
                simp [h1, h2, h3]
              · by_cases h2 : s.1 = j
                · simp [h2]
                · have h3 : ¬ s.1 < j + 1 := by omega
                  simp [h1, h2, h3]
            simp_rw [hpt, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨j, by omega⟩]
            · simp [Fin.succ, Fin.castSucc]
            · intro s _ hs
              have hne : s.1 ≠ j := fun h => hs (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsplit, ← add_assoc, ih hj']
          ring
      exact (htele k.1 (by omega)).symm
    -- Exact additivity of `|v a - v b|` across thresholds (all terms have the same sign!)
    have habs_decomp : ∀ a b : G, |v a - v b| = ∑ s : Fin r, lam s * |w s a - w s b| := by
      intro a b
      have hdiff_eq : v a - v b = ∑ s : Fin r, lam s * (w s a - w s b) := by
        rw [hv_decomp a, hv_decomp b]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdiff_eq]
      rcases le_total (v b) (v a) with hba | hab
      · have hnn : ∀ s : Fin r, 0 ≤ lam s * (w s a - w s b) := fun s => by
          refine mul_nonneg (hlam_nonneg s) ?_
          dsimp [w]
          by_cases h1 : y s.succ ≤ v b
          · have h2 : y s.succ ≤ v a := h1.trans hba
            simp only [h1, h2, ↓reduceIte]; norm_num
          · split_ifs <;> norm_num
        rw [abs_of_nonneg (Finset.sum_nonneg fun s _ => hnn s)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hw0 : 0 ≤ w s a - w s b := by
          dsimp [w]
          by_cases h1 : y s.succ ≤ v b
          · have h2 : y s.succ ≤ v a := h1.trans hba
            simp only [h1, h2, ↓reduceIte]; norm_num
          · split_ifs <;> norm_num
        rw [abs_of_nonneg hw0]
      · have hnp : ∀ s : Fin r, lam s * (w s a - w s b) ≤ 0 := fun s => by
          refine mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg s) ?_
          dsimp [w]
          by_cases h1 : y s.succ ≤ v a
          · have h2 : y s.succ ≤ v b := h1.trans hab
            simp only [h1, h2, ↓reduceIte]; norm_num
          · split_ifs <;> norm_num
        rw [abs_of_nonpos (Finset.sum_nonpos fun s _ => hnp s), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hw0 : w s a - w s b ≤ 0 := by
          dsimp [w]
          by_cases h1 : y s.succ ≤ v a
          · have h2 : y s.succ ≤ v b := h1.trans hab
            simp only [h1, h2, ↓reduceIte]; norm_num
          · split_ifs <;> norm_num
        rw [abs_of_nonpos hw0, mul_neg]
    -- Apply additivity to `Φ(v)`, subadditivity to `Φ(v')`, and sum `potentialPhi_drop_bool`
    have hPhi_v : potentialPhi v = ∑ s : Fin r, lam s * potentialPhi (w s) := by
      simp only [potentialPhi, habs_decomp, Finset.mul_sum]
      calc ∑ a : G, ∑ b : G, ∑ s : Fin r, lam s * |w s a - w s b|
          = ∑ a : G, ∑ s : Fin r, ∑ b : G, lam s * |w s a - w s b| :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ s : Fin r, ∑ a : G, ∑ b : G, lam s * |w s a - w s b| := Finset.sum_comm
    have hPhi_v' :
        potentialPhi (fun a => (1 - q) * v a + q * v (e a)) ≤
          ∑ s : Fin r, lam s * potentialPhi (fun a => (1 - q) * w s a + q * w s (e a)) := by
      have hv' : (fun a => (1 - q) * v a + q * v (e a)) =
          fun a => (∑ s : Fin r, lam s * ((1 - q) * w s a + q * w s (e a))) + y 0 := by
        funext a
        rw [hv_decomp a, hv_decomp (e a)]
        simp_rw [mul_add, Finset.mul_sum]
        rw [add_add_add_comm, ← Finset.sum_add_distrib]
        have hsum_eq :
            ∑ s : Fin r, ((1 - q) * (lam s * w s a) + q * (lam s * w s (e a))) =
              ∑ s : Fin r, (lam s * ((1 - q) * w s a) + lam s * (q * w s (e a))) :=
          Finset.sum_congr rfl fun s _ => by ring
        rw [hsum_eq]; ring
      rw [hv', potentialPhi_add_const]
      refine (potentialPhi_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [potentialPhi_smul _ (hlam_nonneg s)]
    have hdiff_v :
        ∑ a : G, |v a - v (e a)| = ∑ s : Fin r, lam s * ∑ a : G, |w s a - w s (e a)| := by
      simp_rw [habs_decomp, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hdiff_v, hPhi_v, Finset.mul_sum]
    calc ∑ s : Fin r, 2 * min q (1 - q) * (lam s * ∑ a : G, |w s a - w s (e a)|)
        = ∑ s : Fin r, lam s * (2 * min q (1 - q) * ∑ a : G, |w s a - w s (e a)|) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ∑ s : Fin r, lam s *
            (potentialPhi (w s) - potentialPhi (fun a => (1 - q) * w s a + q * w s (e a))) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left
              (potentialPhi_drop_bool e hq0 hq1 (w s) (hw_bool s)) (hlam_nonneg s)
      _ = (∑ s : Fin r, lam s * potentialPhi (w s)) -
            ∑ s : Fin r, lam s * potentialPhi (fun a => (1 - q) * w s a + q * w s (e a)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ ≤ (∑ s : Fin r, lam s * potentialPhi (w s)) -
            potentialPhi (fun a => (1 - q) * v a + q * v (e a)) := by
          linarith

/-! ### Block Fourier operators and LPV22 level-`k` Fourier `L₁` bound -/

/-- The averaging operator `A_f` of a block function `f : (I → Bool) → G` acting on `v : G → ℝ`:
`(blockAvg f v) a = 𝔼_{u}[v (a * f u)]`. -/
@[expose] noncomputable def blockAvg {n : ℕ} {G : Type*} [Group G] {I : Finset (Fin n)}
    (f : (I → Bool) → G) (v : G → ℝ) (a : G) : ℝ :=
  ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, v (a * f u)

/-- The Fourier operator `M̂_f(T)` of a block function `f : (I → Bool) → G` at a subset `T ⊆ I`:
`(blockFourier f T v) a = 𝔼_{u}[v (a * f u) * χ_T(u)]`. -/
@[expose] noncomputable def blockFourier {n : ℕ} {G : Type*} [Group G] {I : Finset (Fin n)}
    (f : (I → Bool) → G) (T : Finset I) (v : G → ℝ) (a : G) : ℝ :=
  ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, v (a * f u) * chi ℝ T u

/-- Pointwise evaluation of `blockFourier`. -/
theorem blockFourier_apply {n : ℕ} {G : Type*} [Group G] {I : Finset (Fin n)}
    (f : (I → Bool) → G) (T : Finset I) (v : G → ℝ) (a : G) :
    blockFourier f T v a = ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, v (a * f u) * chi ℝ T u := rfl

/-- `blockFourier f ∅ = blockAvg f`. -/
theorem blockFourier_empty {n : ℕ} {G : Type*} [Group G] {I : Finset (Fin n)}
    (f : (I → Bool) → G) (v : G → ℝ) :
    blockFourier f ∅ v = blockAvg f v := by
  funext a; simp [blockFourier, blockAvg]

/-- `blockAvg` is an `L₁` contraction on `G → ℝ`. -/
theorem sum_abs_blockAvg_le {n : ℕ} {G : Type*} [Group G] [Fintype G] {I : Finset (Fin n)}
    (f : (I → Bool) → G) (v : G → ℝ) :
    ∑ a : G, |blockAvg f v a| ≤ ∑ a : G, |v a| := by
  have h2I : (0 : ℝ) ≤ ((2 : ℝ) ^ I.card)⁻¹ := by positivity
  calc ∑ a : G, |blockAvg f v a|
      ≤ ∑ a : G, ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, |v (a * f u)| := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [blockAvg, abs_mul, abs_of_nonneg h2I]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h2I
    _ = ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, ∑ a : G, |v (a * f u)| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = ((2 : ℝ) ^ I.card)⁻¹ * ∑ _u : I → Bool, ∑ a : G, |v a| := by
        congr 1
        refine Finset.sum_congr rfl fun u _ =>
          Equiv.sum_comp (Equiv.mulRight (f u)) (fun a => |v a|)
    _ = ∑ a : G, |v a| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp

/-- `blockAvg` does not increase `Φ`. -/
theorem potentialPhi_blockAvg_le {n : ℕ} {G : Type*} [Group G] [Fintype G] {I : Finset (Fin n)}
    (f : (I → Bool) → G) (v : G → ℝ) :
    potentialPhi (blockAvg f v) ≤ potentialPhi v := by
  have hrew : blockAvg f v = fun a => ∑ u : I → Bool, ((2 : ℝ) ^ I.card)⁻¹ * v (a * f u) := by
    funext a; simp [blockAvg, Finset.mul_sum]
  rw [hrew]
  refine (potentialPhi_sum_le Finset.univ _).trans ?_
  have hterm : ∀ u : I → Bool,
      potentialPhi (fun a => ((2 : ℝ) ^ I.card)⁻¹ * v (a * f u)) =
        ((2 : ℝ) ^ I.card)⁻¹ * potentialPhi v := fun u => by
    rw [potentialPhi_smul _ (by positivity)]
    congr 1
    exact potentialPhi_comp_equiv (Equiv.mulRight (f u)) v
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcancel : (2 : ℝ) ^ I.card * (((2 : ℝ) ^ I.card)⁻¹ * potentialPhi v) = potentialPhi v := by
    field_simp
  rw [hcancel]

/-- **Block Fourier-to-Potential-Drop Lemma**: for any block function `f : (I → Bool) → G` over a
finite group `G` of order `m` and any nonempty `T ⊆ I`,
`∑_{a ∈ G} |(blockFourier f T v) a| ≤ (m / 2) * (Φ(v) - Φ(blockAvg f v))`. -/
theorem block_fourier_l1_le_potentialPhi_drop {n : ℕ} {G : Type*} [Group G] [Fintype G]
    {I : Finset (Fin n)} (f : (I → Bool) → G) {T : Finset I} (hT : T.Nonempty)
    (v : G → ℝ) :
    ∑ a : G, |blockFourier f T v a| ≤
      ((Fintype.card G : ℝ) / 2) * (potentialPhi v - potentialPhi (blockAvg f v)) := by
  classical
  -- Probability distribution `p g = Pr_u[f u = g]`
  let p (g : G) : ℝ :=
    ((2 : ℝ) ^ I.card)⁻¹ * ((Finset.univ.filter fun u : I → Bool => f u = g).card : ℝ)
  have hp_nonneg : ∀ g : G, 0 ≤ p g := fun g => by positivity
  have hp_sum : ∑ g : G, p g = 1 := by
    rw [← Finset.mul_sum]
    have hcard : ∑ g : G, (Finset.univ.filter fun u : I → Bool => f u = g).card = 2 ^ I.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [Fintype.card_fun, Fintype.card_coe] using h.symm
    rw [← Nat.cast_sum, hcard, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]
  -- Pick `g₀ : G` maximizing `p g₀`, so `p g₀ ≥ 1 / |G|`
  obtain ⟨g₀, _, hg₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset G) p Finset.univ_nonempty
  have hg₀_ge : (Fintype.card G : ℝ)⁻¹ ≤ p g₀ := by
    have hcard_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hsum_le : (1 : ℝ) ≤ (Fintype.card G : ℝ) * p g₀ := by
      calc (1 : ℝ) = ∑ g : G, p g := hp_sum.symm
        _ ≤ ∑ _g : G, p g₀ := Finset.sum_le_sum fun g _ => hg₀_max g (Finset.mem_univ g)
        _ = (Fintype.card G : ℝ) * p g₀ := by simp
    exact (inv_le_iff_one_le_mul₀' hcard_pos).mpr hsum_le
  have havg_eq : ∀ a : G, blockAvg f v a = ∑ g : G, p g * v (a * g) := by
    intro a
    rw [blockAvg, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hc : ∀ u ∈ Finset.univ.filter (fun u : I → Bool => f u = g), v (a * f u) = v (a * g) :=
      fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    dsimp [p]; ring
  -- Bound LHS by `∑_{g ≠ g₀} p g * ∑_a |v (a * g) - v (a * g₀)|`
  have hlhs_le : ∑ a : G, |blockFourier f T v a| ≤
      ∑ g ∈ Finset.univ.erase g₀, p g * ∑ a : G, |v (a * g) - v (a * g₀)| := by
    have hchi0 : ∑ u : I → Bool, chi ℝ T u = 0 := by
      rw [sum_chi]
      simp only [hT.ne_empty, ↓reduceIte]
    have hshift : ∀ a : G, blockFourier f T v a =
        ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, (v (a * f u) - v (a * g₀)) * chi ℝ T u := by
      intro a
      simp only [blockFourier, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hchi0,
        mul_zero, sub_zero]
    calc ∑ a : G, |blockFourier f T v a|
        ≤ ∑ a : G, ((2 : ℝ) ^ I.card)⁻¹ * ∑ u : I → Bool, |v (a * f u) - v (a * g₀)| := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hshift a, abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          rw [abs_mul, abs_chi, mul_one]
      _ = ∑ a : G, ∑ g : G, p g * |v (a * g) - v (a * g₀)| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hc : ∀ u ∈ Finset.univ.filter (fun u : I → Bool => f u = g),
              |v (a * f u) - v (a * g₀)| = |v (a * g) - v (a * g₀)| :=
            fun u hu => by rw [(Finset.mem_filter.mp hu).2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          dsimp [p]; ring
      _ = ∑ g : G, p g * ∑ a : G, |v (a * g) - v (a * g₀)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ g ∈ Finset.univ.erase g₀, p g * ∑ a : G, |v (a * g) - v (a * g₀)| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
          simp
  -- Split cases: `p g₀ = 1` vs `p g₀ < 1`
  by_cases h1 : p g₀ = 1
  · have hp0 : ∀ g ∈ Finset.univ.erase g₀, p g = 0 := by
      have hrest : ∑ g ∈ Finset.univ.erase g₀, p g = 0 := by
        have h := hp_sum
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀), h1] at h
        linarith
      exact fun g hg =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => hp_nonneg g')).mp hrest g hg
    have hlhs0 : ∑ a : G, |blockFourier f T v a| = 0 := by
      have hle : ∑ a : G, |blockFourier f T v a| ≤ 0 := by
        refine hlhs_le.trans ?_
        rw [Finset.sum_eq_zero fun g hg => by rw [hp0 g hg, zero_mul]]
      exact le_antisymm hle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [hlhs0]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (potentialPhi_blockAvg_le f v))
  · have hp_le1 : p g₀ ≤ 1 := by
      calc p g₀ ≤ ∑ g : G, p g := Finset.single_le_sum (fun g _ => hp_nonneg g) (Finset.mem_univ g₀)
        _ = 1 := hp_sum
    have hq_pos : 0 < 1 - p g₀ := by
      have : p g₀ < 1 := lt_of_le_of_ne hp_le1 h1
      linarith
    set q : ℝ := 1 - p g₀
    have hq_le1 : q ≤ 1 := by linarith [hp_nonneg g₀]
    have hsum_rest : ∑ g ∈ Finset.univ.erase g₀, p g = q := by
      have h := hp_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)] at h
      linarith
    -- Express `blockAvg f v` as a convex combination
    -- `∑_{g ≠ g₀} (p g / q) * ((1 - q) v(· g₀) + q v(· g))`
    have havg_conv : blockAvg f v = fun a =>
        ∑ g ∈ Finset.univ.erase g₀,
          (p g / q) * ((1 - q) * v (a * g₀) + q * v (a * g)) := by
      funext a
      rw [havg_eq a, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      have hrew : ∀ g ∈ Finset.univ.erase g₀,
          (p g / q) * ((1 - q) * v (a * g₀) + q * v (a * g)) =
            (p g / q) * ((1 - q) * v (a * g₀)) + p g * v (a * g) := fun g _ => by
        field_simp [hq_pos.ne']
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        hsum_rest, div_self hq_pos.ne', one_mul]
      have h1q : 1 - q = p g₀ := by dsimp [q]; ring
      rw [h1q]
    have hPhi_drop :
        ∑ g ∈ Finset.univ.erase g₀,
          (p g / q) * (2 * min q (1 - q) * ∑ a : G, |v (a * g₀) - v (a * g)|) ≤
          potentialPhi v - potentialPhi (blockAvg f v) := by
      have hPhi_le : potentialPhi (blockAvg f v) ≤
          ∑ g ∈ Finset.univ.erase g₀,
            (p g / q) * potentialPhi (fun a => (1 - q) * v (a * g₀) + q * v (a * g)) := by
        rw [havg_conv]
        refine (potentialPhi_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
        rw [potentialPhi_smul _ (div_nonneg (hp_nonneg g) hq_pos.le)]
      have hPhi_split : potentialPhi v =
          ∑ g ∈ Finset.univ.erase g₀, (p g / q) * potentialPhi (fun a => v (a * g₀)) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hsum_rest, div_self hq_pos.ne', one_mul]
        exact (potentialPhi_comp_equiv (Equiv.mulRight g₀) v).symm
      calc ∑ g ∈ Finset.univ.erase g₀,
              (p g / q) * (2 * min q (1 - q) * ∑ a : G, |v (a * g₀) - v (a * g)|)
          ≤ ∑ g ∈ Finset.univ.erase g₀,
              (p g / q) * (potentialPhi (fun a => v (a * g₀)) -
                potentialPhi (fun a => (1 - q) * v (a * g₀) + q * v (a * g))) := by
            refine Finset.sum_le_sum fun g _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hp_nonneg g) hq_pos.le)
            let v₀ : G → ℝ := fun a => v (a * g₀)
            let e : G ≃ G := Equiv.mulRight (g * g₀⁻¹)
            have he : ∀ a : G, v₀ (e a) = v (a * g) := fun a => by
              simp [v₀, e, mul_assoc]
            have hdrop := potentialPhi_drop_bijection e hq_pos.le hq_le1 v₀
            simpa [v₀, he] using hdrop
        _ = potentialPhi v - ∑ g ∈ Finset.univ.erase g₀,
              (p g / q) * potentialPhi (fun a => (1 - q) * v (a * g₀) + q * v (a * g)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← hPhi_split]
        _ ≤ potentialPhi v - potentialPhi (blockAvg f v) := by linarith
    -- Compare `(p g / q) * 2 * min q (1 - q) ≥ (2 / |G|) * p g`
    have hcoeff : ∀ g ∈ Finset.univ.erase g₀,
        (2 / (Fintype.card G : ℝ)) * p g ≤ (p g / q) * (2 * min q (1 - q)) := by
      intro g _
      have hcard_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      have hmin_ge : q / (Fintype.card G : ℝ) ≤ min q (1 - q) := by
        refine le_min ?_ ?_
        · have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
          exact div_le_self hq_pos.le h1
        · have h1q : 1 - q = p g₀ := by dsimp [q]; ring
          rw [h1q]
          calc q / (Fintype.card G : ℝ) ≤ 1 / (Fintype.card G : ℝ) :=
                div_le_div_of_nonneg_right hq_le1 hcard_pos.le
            _ = (Fintype.card G : ℝ)⁻¹ := one_div _
            _ ≤ p g₀ := hg₀_ge
      have hstep : (2 / (Fintype.card G : ℝ)) * p g =
          (p g / q) * (2 * (q / (Fintype.card G : ℝ))) := by
        field_simp [hq_pos.ne', hcard_pos.ne']
      rw [hstep]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hp_nonneg g) hq_pos.le)
    have hcard_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hcombined : (2 / (Fintype.card G : ℝ)) *
        (∑ g ∈ Finset.univ.erase g₀, p g * ∑ a : G, |v (a * g) - v (a * g₀)|) ≤
        potentialPhi v - potentialPhi (blockAvg f v) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun g hg => ?_).trans hPhi_drop
      have hsym : ∑ a : G, |v (a * g) - v (a * g₀)| = ∑ a : G, |v (a * g₀) - v (a * g)| :=
        Finset.sum_congr rfl fun a _ => abs_sub_comm _ _
      rw [hsym]
      calc (2 / (Fintype.card G : ℝ)) * (p g * ∑ a : G, |v (a * g₀) - v (a * g)|)
          = ((2 / (Fintype.card G : ℝ)) * p g) * ∑ a : G, |v (a * g₀) - v (a * g)| := by ring
        _ ≤ ((p g / q) * (2 * min q (1 - q))) * ∑ a : G, |v (a * g₀) - v (a * g)| :=
            mul_le_mul_of_nonneg_right (hcoeff g hg) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = (p g / q) * (2 * min q (1 - q) * ∑ a : G, |v (a * g₀) - v (a * g)|) := by ring
    have hpos : (0 : ℝ) < 2 / (Fintype.card G : ℝ) := by positivity
    have hle := (le_div_iff₀' hpos).mpr hcombined
    have hdiv : (potentialPhi v - potentialPhi (blockAvg f v)) / (2 / (Fintype.card G : ℝ)) =
        ((Fintype.card G : ℝ) / 2) * (potentialPhi v - potentialPhi (blockAvg f v)) := by
      field_simp [hcard_pos.ne']
    rw [hdiv] at hle
    exact hlhs_le.trans hle

/-- Vector-valued Fourier coefficient of `x ↦ v (a * ∏_{i < j} f_i (x_{I_i}))` on the first `j`
blocks of a spill-free block product `B`, evaluated at `S : Finset (Fin n)`. -/
@[expose] noncomputable def prefixBlockFourier {n ℓ w : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (S : Finset (Fin n)) (v : G → ℝ) : G → ℝ :=
  fun a =>
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n,
      v (a * ((List.finRange j).map fun i =>
        B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
          ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod) * chi ℝ S x

/-- Pointwise evaluation of `prefixBlockFourier`. -/
theorem prefixBlockFourier_apply {n ℓ w : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (S : Finset (Fin n)) (v : G → ℝ) (a : G) :
    prefixBlockFourier B j hj S v a =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n,
        v (a * ((List.finRange j).map fun i =>
          B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
            ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod) * chi ℝ S x := rfl

/-- Splitting off the last block `j` in `prefixBlockFourier` factors it through `blockFourier`
on `B.blocks j`. -/
theorem prefixBlockFourier_succ {n ℓ w : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j < ℓ) (S : Finset (Fin n)) (v : G → ℝ) :
    let Ij := B.blocks ⟨j, hj⟩
    let Tj : Finset Ij := Finset.univ.filter fun u : Ij => u.1 ∈ S
    prefixBlockFourier B (j + 1) hj S v =
      prefixBlockFourier B j hj.le (S \ Ij) (blockFourier (B.blockFn ⟨j, hj⟩) Tj v) := by
  classical
  intro Ij Tj
  funext a
  -- Partition `BitString n` into `(Ij → Bool) × ({i : Fin n // i ∉ Ij} → Bool)`
  let eSplit : BitString n ≃ (Ij → Bool) × ({i : Fin n // i ∉ Ij} → Bool) :=
    { toFun := fun x => (Ij.restrict x, fun i => x i.1)
      invFun := fun p i => if h : i ∈ Ij then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x => by funext i; by_cases h : i ∈ Ij <;> simp [h]
      right_inv := fun ⟨u, r⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [hi] }
  let pref (x : BitString n) : G :=
    ((List.finRange j).map fun i =>
      B.blockFn ⟨i.1, lt_trans i.2 hj⟩
        ((B.blocks ⟨i.1, lt_trans i.2 hj⟩).restrict x)).prod
  have hprefix_indep : ∀ (u₁ u₂ : Ij → Bool) (r : {i : Fin n // i ∉ Ij} → Bool),
      pref (eSplit.symm (u₁, r)) = pref (eSplit.symm (u₂, r)) := by
    intro u₁ u₂ r
    dsimp only [pref]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    congr 1
    funext ⟨idx, hidx⟩
    have hdisj : Disjoint (B.blocks ⟨i.1, lt_trans i.2 hj⟩) Ij :=
      B.pairwise_disjoint (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hnot : idx ∉ Ij := Finset.disjoint_left.mp hdisj hidx
    simp [eSplit, hnot]
  have hchi_split : ∀ (u : Ij → Bool) (r : {i : Fin n // i ∉ Ij} → Bool),
      chi ℝ S (eSplit.symm (u, r)) = chi ℝ (S \ Ij) (eSplit.symm (u, r)) * chi ℝ Tj u := by
    intro u r
    have hpart : S = (S \ Ij) ∪ (S ∩ Ij) := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint (S \ Ij) (S ∩ Ij) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    conv_lhs =>
      rw [hpart, chi_eq_prod_signVal, Finset.prod_union hdisj, ← chi_eq_prod_signVal]
    congr 1
    rw [chi_eq_prod_signVal]
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).2⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hi).1⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun (t : Ij) ht => ⟨t.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2, t.2⟩, rfl⟩)
      (fun i hi => by
        have hmem : i ∈ Ij := (Finset.mem_inter.mp hi).2
        simp [eSplit, hmem])
  have hchi_sdiff_indep : ∀ (u₁ u₂ : Ij → Bool) (r : {i : Fin n // i ∉ Ij} → Bool),
      chi ℝ (S \ Ij) (eSplit.symm (u₁, r)) = chi ℝ (S \ Ij) (eSplit.symm (u₂, r)) := by
    intro u₁ u₂ r
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hnot : i ∉ Ij := (Finset.mem_sdiff.mp hi).2
    simp [eSplit, hnot]
  have hprod_succ : ∀ x : BitString n,
      ((List.finRange (j + 1)).map fun i =>
        B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
          ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod =
      pref x * B.blockFn ⟨j, hj⟩ (Ij.restrict x) := by
    intro x
    rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_map]
    rfl
  simp only [prefixBlockFourier]
  simp_rw [hprod_succ]
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  -- For fixed `r`, `pref` and `chi (S \ Ij)` do not depend on `u`
  let u₀ : Ij → Bool := fun _ => false
  have hlhs_r :
      ∑ u : Ij → Bool,
          v (a * (pref (eSplit.symm (u, r)) *
            B.blockFn ⟨j, hj⟩ (Ij.restrict (eSplit.symm (u, r))))) *
            chi ℝ S (eSplit.symm (u, r)) =
        (∑ u : Ij → Bool,
          v (a * pref (eSplit.symm (u₀, r)) * B.blockFn ⟨j, hj⟩ u) * chi ℝ Tj u) *
            chi ℝ (S \ Ij) (eSplit.symm (u₀, r)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hres : Ij.restrict (eSplit.symm (u, r)) = u := by
      funext ⟨i, hi⟩; simp [eSplit, hi]
    rw [hres, hprefix_indep u u₀ r, hchi_split u r, hchi_sdiff_indep u u₀ r, ← mul_assoc a]
    ring
  have hrhs_r :
      ∑ u : Ij → Bool,
          blockFourier (B.blockFn ⟨j, hj⟩) Tj v (a * pref (eSplit.symm (u, r))) *
            chi ℝ (S \ Ij) (eSplit.symm (u, r)) =
        (∑ u : Ij → Bool,
          v (a * pref (eSplit.symm (u₀, r)) * B.blockFn ⟨j, hj⟩ u) * chi ℝ Tj u) *
            chi ℝ (S \ Ij) (eSplit.symm (u₀, r)) := by
    have hconst : ∀ u : Ij → Bool,
        blockFourier (B.blockFn ⟨j, hj⟩) Tj v (a * pref (eSplit.symm (u, r))) *
          chi ℝ (S \ Ij) (eSplit.symm (u, r)) =
        blockFourier (B.blockFn ⟨j, hj⟩) Tj v (a * pref (eSplit.symm (u₀, r))) *
          chi ℝ (S \ Ij) (eSplit.symm (u₀, r)) := fun u => by
      rw [hprefix_indep u u₀ r, hchi_sdiff_indep u u₀ r]
    rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, blockFourier]
    have hc : (2 : ℝ) ^ Ij.card * (((2 : ℝ) ^ Ij.card)⁻¹ *
        ∑ u : Ij → Bool, v (a * pref (eSplit.symm (u₀, r)) * B.blockFn ⟨j, hj⟩ u) * chi ℝ Tj u) =
        ∑ u : Ij → Bool, v (a * pref (eSplit.symm (u₀, r)) * B.blockFn ⟨j, hj⟩ u) * chi ℝ Tj u := by
      field_simp
    calc (2 : ℝ) ^ Ij.card * ((((2 : ℝ) ^ Ij.card)⁻¹ *
            ∑ u : Ij → Bool,
              v (a * pref (eSplit.symm (u₀, r)) * B.blockFn ⟨j, hj⟩ u) * chi ℝ Tj u) *
            chi ℝ (S \ Ij) (eSplit.symm (u₀, r)))
        = ((2 : ℝ) ^ Ij.card * (((2 : ℝ) ^ Ij.card)⁻¹ *
            ∑ u : Ij → Bool,
              v (a * pref (eSplit.symm (u₀, r)) * B.blockFn ⟨j, hj⟩ u) * chi ℝ Tj u)) *
            chi ℝ (S \ Ij) (eSplit.symm (u₀, r)) := by ring
      _ = _ := by rw [hc]
  rw [hlhs_r, hrhs_r]

/-- Helper: if `S` is not contained in `⋃_{i < j} B.blocks i`, then
`prefixBlockFourier B j hj S v = 0`. -/
theorem prefixBlockFourier_eq_zero_of_not_subset {n ℓ w : ℕ} {G : Type*} [Group G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (S : Finset (Fin n))
    (hnot : ¬ S ⊆ (Finset.univ : Finset (Fin j)).biUnion
      fun i => B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩)
    (v : G → ℝ) :
    prefixBlockFourier B j hj S v = 0 := by
  classical
  obtain ⟨idx, hidxS, hidxNot⟩ := Finset.not_subset.mp hnot
  let flip : BitString n ≃ BitString n :=
    { toFun := fun x i => if i = idx then !x i else x i
      invFun := fun x i => if i = idx then !x i else x i
      left_inv := fun x => by funext i; by_cases h : i = idx <;> simp [h]
      right_inv := fun x => by funext i; by_cases h : i = idx <;> simp [h] }
  funext a
  simp only [prefixBlockFourier, Pi.zero_apply]
  suffices hsum : ∑ x : BitString n,
      v (a * ((List.finRange j).map fun i =>
        B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
          ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod) * chi ℝ S x = 0 by
    rw [hsum, mul_zero]
  have hneg :
      ∑ x : BitString n,
        v (a * ((List.finRange j).map fun i =>
          B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
            ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod) * chi ℝ S x =
      -(∑ x : BitString n,
        v (a * ((List.finRange j).map fun i =>
          B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
            ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod) * chi ℝ S x) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hprod_eq :
        ((List.finRange j).map fun i =>
          B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
            ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict (flip x))).prod =
        ((List.finRange j).map fun i =>
          B.blockFn ⟨i.1, lt_of_lt_of_le i.2 hj⟩
            ((B.blocks ⟨i.1, lt_of_lt_of_le i.2 hj⟩).restrict x)).prod := by
      congr 1
      refine List.map_congr_left fun i _ => ?_
      congr 1
      funext ⟨k, hk⟩
      have hne : k ≠ idx := by
        intro h
        subst h
        exact hidxNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hk⟩)
      simp [flip, hne]
    have hchi_neg : chi ℝ S (flip x) = -chi ℝ S x := by
      rw [chi_eq_prod_signVal, chi_eq_prod_signVal, ← Finset.mul_prod_erase _ _ hidxS,
        ← Finset.mul_prod_erase _ _ hidxS]
      have hrest : ∏ i ∈ S.erase idx, signVal (flip x i) = ∏ i ∈ S.erase idx, signVal (x i) :=
        Finset.prod_congr rfl fun i hi => by simp [flip, (Finset.mem_erase.mp hi).1]
      rw [hrest]
      have hflip : signVal (flip x idx) = -signVal (x idx) := by
        change signVal (if idx = idx then !x idx else x idx) = -signVal (x idx)
        simp only [↓reduceIte]
        cases x idx <;> norm_num [signVal]
      rw [hflip, neg_mul]
    rw [hprod_eq, hchi_neg, mul_neg]
  linarith

/-- Helper: `prefixBlockFourier` at `S = ∅` is an `L₁` contraction. -/
private theorem sum_abs_prefixBlockFourier_empty_le {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G]
    (B : BlockProduct n ℓ w 0 G) (j : ℕ) (hj : j ≤ ℓ) (v : G → ℝ) :
    ∑ a : G, |prefixBlockFourier B j hj ∅ v a| ≤ ∑ a : G, |v a| := by
  induction j generalizing v with
  | zero =>
    simp only [prefixBlockFourier, List.finRange_zero, List.map_nil, List.prod_nil, mul_one,
      chi_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
    have h : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * v a) = v a := by field_simp
    rw [h]
  | succ j ih =>
    have h := prefixBlockFourier_succ B j hj ∅ v
    dsimp only at h
    have hsdiff : (∅ : Finset (Fin n)) \ B.blocks ⟨j, hj⟩ = ∅ := by simp
    have hfilt :
        (Finset.univ.filter fun u : B.blocks ⟨j, hj⟩ => u.1 ∈ (∅ : Finset (Fin n))) = ∅ := by
      simp
    rw [hsdiff, hfilt, blockFourier_empty] at h
    rw [h]
    exact (ih (Nat.le_of_succ_le hj) _).trans (sum_abs_blockAvg_le _ _)

private theorem choose_le_pow_nat (n r : ℕ) : n.choose r ≤ n ^ r := by
  have hmul : n.choose r * r.factorial ≤ n ^ r := by
    calc n.choose r * r.factorial
        = n.descFactorial r := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ n ^ r := Nat.descFactorial_le_pow n r
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)) hmul

/-- **LPV22 / RSV13 Level-`k` Fourier `L₁` Bound for `(ℓ, w, 0)`-block products over any group**:
for any spill-free `(ℓ, w, 0)`-block product `B` over `G` (`m = |G|`), any `j ≤ ℓ`, any `k ≥ 1`,
and any `v : G → ℝ`:
`∑_{S : #S = k} ∑_{a ∈ G} |prefixBlockFourier B j hj S v a| ≤ (2 m² max 1 w)^k · Φ(v)`. -/
theorem lpv_fourier_l1_bound {n ℓ w : ℕ} {G : Type*} [Group G] [Fintype G]
    (B : BlockProduct n ℓ w 0 G) :
    ∀ k : ℕ, 1 ≤ k → ∀ (j : ℕ) (hj : j ≤ ℓ) (v : G → ℝ),
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ a : G, |prefixBlockFourier B j hj S v a| ≤
        (2 * (Fintype.card G : ℝ) ^ 2 * (max 1 w : ℝ)) ^ k * potentialPhi v := by
  classical
  let m : ℝ := (Fintype.card G : ℝ)
  let C : ℝ := 2 * m ^ 2 * (max 1 w : ℝ)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := G)
  have hw1 : (1 : ℝ) ≤ (max 1 w : ℝ) := by exact_mod_cast le_max_left 1 w
  have hC_pos : 0 < C := by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk j hj v
    -- Prove by induction on `j` that `LHS(j, v) ≤ C ^ k * (Φ(v) - Φ(prefixAvg B j v))`!
    suffices hstrong : ∀ (j : ℕ) (hj : j ≤ ℓ) (v : G → ℝ),
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ a : G, |prefixBlockFourier B j hj S v a| ≤
          C ^ k * (potentialPhi v - potentialPhi (prefixBlockFourier B j hj ∅ v)) by
      refine (hstrong j hj v).trans ?_
      have hnn : 0 ≤ potentialPhi (prefixBlockFourier B j hj ∅ v) := potentialPhi_nonneg _
      nlinarith [pow_nonneg hC_pos.le k]
    intro j hj
    induction j with
    | zero =>
      intro v
      have hzero : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          prefixBlockFourier B 0 hj S v = 0 := by
        intro S hS
        apply prefixBlockFourier_eq_zero_of_not_subset B 0 hj S
        intro hsub
        have hSempty : S = ∅ := Finset.subset_empty.mp (by simpa using hsub)
        have hcard := (Finset.mem_powersetCard.mp hS).2
        rw [hSempty, Finset.card_empty] at hcard
        omega
      have hlhs : ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ a : G, |prefixBlockFourier B 0 hj S v a| = 0 :=
        Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun a _ => by rw [hzero S hS]; simp
      have h0 : prefixBlockFourier B 0 hj ∅ v = v := by
        funext a
        simp only [prefixBlockFourier, List.finRange_zero, List.map_nil, List.prod_nil, mul_one,
          chi_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      rw [hlhs, h0, sub_self, mul_zero]
    | succ j ih_j =>
      intro v
      let Ij := B.blocks ⟨j, hj⟩
      let fj := B.blockFn ⟨j, hj⟩
      have hj_le : j ≤ ℓ := Nat.le_of_succ_le hj
      -- Split `S ∈ powersetCard k univ` by `S ∩ Ij = ∅` vs `(S ∩ Ij).Nonempty`
      have hsplit :
          ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a| =
          (∑ S ∈ (Finset.powersetCard k Finset.univ).filter (fun S => Disjoint S Ij),
            ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a|) +
          (∑ S ∈ (Finset.powersetCard k Finset.univ).filter (fun S => ¬ Disjoint S Ij),
            ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a|) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      -- Part 1: `Disjoint S Ij` -> `Tj = ∅`, reduces to `ih_j (blockAvg fj v)`
      have hpart1 :
          ∑ S ∈ (Finset.powersetCard k Finset.univ).filter (fun S => Disjoint S Ij),
            ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a| ≤
          C ^ k * (potentialPhi (blockAvg fj v) -
            potentialPhi (prefixBlockFourier B (j + 1) hj ∅ v)) := by
        have havg_eq : prefixBlockFourier B (j + 1) hj ∅ v =
            prefixBlockFourier B j hj_le ∅ (blockAvg fj v) := by
          have h := prefixBlockFourier_succ B j hj ∅ v
          dsimp only at h
          have h1 : (∅ : Finset (Fin n)) \ Ij = ∅ := by simp
          have h2 : (Finset.univ.filter fun u : Ij => u.1 ∈ (∅ : Finset (Fin n))) = ∅ := by simp
          rw [h1, h2, blockFourier_empty] at h
          exact h
        rw [havg_eq]
        have hterm : ∀ S ∈ (Finset.powersetCard k Finset.univ).filter (fun S => Disjoint S Ij),
            ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a| =
              ∑ a : G, |prefixBlockFourier B j hj_le S (blockAvg fj v) a| := by
          intro S hS
          have hdisj : Disjoint S Ij := (Finset.mem_filter.mp hS).2
          have hsucc := prefixBlockFourier_succ B j hj S v
          dsimp only at hsucc
          have hsdiff : S \ Ij = S := Finset.sdiff_eq_self_of_disjoint hdisj
          have hfilt : (Finset.univ.filter fun u : Ij => u.1 ∈ S) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro u _ huS
            exact Finset.disjoint_left.mp hdisj huS u.2
          rw [hsdiff, hfilt, blockFourier_empty] at hsucc
          rw [hsucc]
        rw [Finset.sum_congr rfl hterm]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
            (ih_j hj_le (blockAvg fj v))
      -- Part 2: `¬ Disjoint S Ij` -> group by `T = S ∩ Ij` of size `t ∈ {1, ..., k}`
      have hpart2 :
          ∑ S ∈ (Finset.powersetCard k Finset.univ).filter (fun S => ¬ Disjoint S Ij),
            ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a| ≤
          C ^ k * (potentialPhi v - potentialPhi (blockAvg fj v)) := by
        -- Group `S` by `T_sub := (Finset.univ.filter fun u : Ij => u.1 ∈ S)` (nonempty, size `≤ k`)
        let mapT (S : Finset (Fin n)) : Finset Ij := Finset.univ.filter fun u : Ij => u.1 ∈ S
        have hmapT_ne : ∀ S ∈ (Finset.powersetCard k Finset.univ).filter (fun S => ¬ Disjoint S Ij),
            (mapT S).Nonempty ∧ (mapT S).card ≤ k := by
          intro S hS
          have hSk : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          have hnd : ¬ Disjoint S Ij := (Finset.mem_filter.mp hS).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨i, hiS, hiIj⟩ := hnd
          refine ⟨⟨⟨i, hiIj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩⟩, ?_⟩
          have hcard : (mapT S).card ≤ S.card := by
            refine Finset.card_le_card_of_injOn Subtype.val
              (fun u hu => (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h => Subtype.ext h)
          omega
        let Tset : Finset (Finset Ij) :=
          Finset.univ.filter fun T : Finset Ij => T.Nonempty ∧ T.card ≤ k
        rw [← Finset.sum_fiberwise_of_maps_to (g := mapT) (t := Tset)
          (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmapT_ne S hS⟩)]
        -- Bound each fiber `T ∈ Tset` of size `t = T.card` (`1 ≤ t ≤ k`)
        have hfiber : ∀ T ∈ Tset,
            ∑ S ∈ ((Finset.powersetCard k Finset.univ).filter (fun S => ¬ Disjoint S Ij)).filter
                (fun S => mapT S = T),
              ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a| ≤
              C ^ (k - T.card) * m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v)) := by
          intro T hT
          obtain ⟨hTne, hTk⟩ := (Finset.mem_filter.mp hT).2
          let uT : G → ℝ := blockFourier fj T v
          have huT_l1 :
              ∑ a : G, |uT a| ≤ (m / 2) * (potentialPhi v - potentialPhi (blockAvg fj v)) :=
            block_fourier_l1_le_potentialPhi_drop fj hTne v
          -- Each `S` in the fiber maps injectively to `S' = S \ Ij` of size `k - T.card`
          have hinj :
              ∑ S ∈ ((Finset.powersetCard k Finset.univ).filter (fun S => ¬ Disjoint S Ij)).filter
                  (fun S => mapT S = T),
                ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a| ≤
              ∑ S' ∈ Finset.powersetCard (k - T.card) (Finset.univ : Finset (Fin n)),
                ∑ a : G, |prefixBlockFourier B j hj_le S' uT a| := by
            have hterm_eq : ∀ S ∈ ((Finset.powersetCard k Finset.univ).filter
                (fun S => ¬ Disjoint S Ij)).filter (fun S => mapT S = T),
                ∑ a : G, |prefixBlockFourier B (j + 1) hj S v a| =
                  ∑ a : G, |prefixBlockFourier B j hj_le (S \ Ij) uT a| := by
              intro S hS
              have hMT : mapT S = T := (Finset.mem_filter.mp hS).2
              have hsucc := prefixBlockFourier_succ B j hj S v
              dsimp only at hsucc
              rw [show (Finset.univ.filter fun u : Ij => u.1 ∈ S) = T from hMT] at hsucc
              rw [hsucc]
            rw [Finset.sum_congr rfl hterm_eq]
            let fib := ((Finset.powersetCard k Finset.univ).filter
              (fun S => ¬ Disjoint S Ij)).filter (fun S => mapT S = T)
            have hinj_on :
                Set.InjOn (fun S : Finset (Fin n) => S \ Ij) (fib : Set (Finset (Fin n))) := by
              intro S₁ hS₁ S₂ hS₂ heq
              have hT₁ : mapT S₁ = T := (Finset.mem_filter.mp hS₁).2
              have hT₂ : mapT S₂ = T := (Finset.mem_filter.mp hS₂).2
              ext i
              by_cases hi : i ∈ Ij
              · have h1 : i ∈ S₁ ↔ (⟨i, hi⟩ : Ij) ∈ mapT S₁ := by simp [mapT]
                have h2 : i ∈ S₂ ↔ (⟨i, hi⟩ : Ij) ∈ mapT S₂ := by simp [mapT]
                rw [h1, h2, hT₁, hT₂]
              · have h1 : i ∈ S₁ ↔ i ∈ S₁ \ Ij := by simp [hi]
                have h2 : i ∈ S₂ ↔ i ∈ S₂ \ Ij := by simp [hi]
                dsimp only at heq
                rw [h1, h2, heq]
            have hsub_img : fib.image (fun S => S \ Ij) ⊆
                Finset.powersetCard (k - T.card) (Finset.univ : Finset (Fin n)) := by
              intro S' hS'
              obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
              have hSk : S.card = k :=
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2
              have hMT : mapT S = T := (Finset.mem_filter.mp hS).2
              have hinter_card : (S ∩ Ij).card = T.card := by
                rw [← hMT]
                refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).2⟩)
                  (fun i hi =>
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hi).1⟩)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun (u : Ij) hu =>
                    ⟨u.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).2, u.2⟩, rfl⟩)
              have hsdiff_card : (S \ Ij).card = k - T.card := by
                have h := Finset.card_sdiff_add_card_inter S Ij
                omega
              exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsdiff_card⟩
            have hsum_img :
                ∑ S' ∈ fib.image (fun S => S \ Ij),
                  ∑ a : G, |prefixBlockFourier B j hj_le S' uT a| =
                ∑ S ∈ fib, ∑ a : G, |prefixBlockFourier B j hj_le (S \ Ij) uT a| :=
              Finset.sum_image hinj_on
            rw [← hsum_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          -- Split `k - T.card = 0` vs `k - T.card ≥ 1`
          by_cases hkT : k - T.card = 0
          · have hsub0 : Finset.powersetCard (k - T.card) (Finset.univ : Finset (Fin n)) = {∅} := by
              rw [hkT]; ext S'; simp
            rw [hsub0, Finset.sum_singleton] at hinj
            refine hinj.trans ((sum_abs_prefixBlockFourier_empty_le B j hj_le uT).trans ?_)
            rw [hkT, pow_zero, one_mul]
            refine huT_l1.trans ?_
            have hdrop0 : 0 ≤ potentialPhi v - potentialPhi (blockAvg fj v) :=
              sub_nonneg.mpr (potentialPhi_blockAvg_le fj v)
            have hm2 : m / 2 ≤ m ^ 2 := by nlinarith [hm1]
            exact mul_le_mul_of_nonneg_right hm2 hdrop0
          · have hpos : 1 ≤ k - T.card := by omega
            have hlt : k - T.card < k := by
              have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
              omega
            refine hinj.trans ((ih (k - T.card) hlt hpos j hj_le uT).trans ?_)
            have hPhi_uT : potentialPhi uT ≤ 2 * m * ∑ a : G, |uT a| :=
              potentialPhi_le_two_card_mul_l1 uT
            have hPhi_le :
                potentialPhi uT ≤ m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v)) := by
              have h1 := mul_le_mul_of_nonneg_left huT_l1 (by positivity : (0 : ℝ) ≤ 2 * m)
              have h2 : 2 * m * ((m / 2) * (potentialPhi v - potentialPhi (blockAvg fj v))) =
                  m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v)) := by ring
              linarith
            have hmul := mul_le_mul_of_nonneg_left hPhi_le (pow_nonneg hC_pos.le (k - T.card))
            linarith
        -- Sum `hfiber` over `T ∈ Tset` grouped by `t = T.card ∈ {1, ..., k}`
        refine (Finset.sum_le_sum hfiber).trans ?_
        have hdrop0 : 0 ≤ potentialPhi v - potentialPhi (blockAvg fj v) :=
          sub_nonneg.mpr (potentialPhi_blockAvg_le fj v)
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 k)
          (fun T hT => Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hT).2.1,
            (Finset.mem_filter.mp hT).2.2⟩)]
        have hcard_T : ∀ t ∈ Finset.Icc 1 k,
            ((Tset.filter fun T : Finset Ij => T.card = t).card : ℝ) ≤ (max 1 w : ℝ) ^ t := by
          intro t ht
          have hsub : Tset.filter (fun T : Finset Ij => T.card = t) ⊆
              Finset.powersetCard t (Finset.univ : Finset Ij) := by
            intro T hT
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hT).2⟩
          have hle : (Tset.filter fun T : Finset Ij => T.card = t).card ≤ Ij.card.choose t := by
            refine (Finset.card_le_card hsub).trans ?_
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
          have hchoose : Ij.card.choose t ≤ (max 1 w) ^ t := by
            calc Ij.card.choose t ≤ Ij.card ^ t := choose_le_pow_nat Ij.card t
              _ ≤ (max 1 w) ^ t :=
                  Nat.pow_le_pow_left ((B.card_blocks ⟨j, hj⟩).trans (le_max_right 1 w)) t
          exact_mod_cast hle.trans hchoose
        calc ∑ t ∈ Finset.Icc 1 k,
              ∑ T ∈ Tset.filter (fun T : Finset Ij => T.card = t),
                C ^ (k - T.card) * m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v))
            ≤ ∑ t ∈ Finset.Icc 1 k,
                (max 1 w : ℝ) ^ t *
                  (C ^ (k - t) * m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v))) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hc : ∀ T ∈ Tset.filter (fun T : Finset Ij => T.card = t),
                  C ^ (k - T.card) * m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v)) =
                  C ^ (k - t) * m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v)) :=
                fun T hT => by rw [(Finset.mem_filter.mp hT).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hcard_T t ht) (by positivity)
          _ ≤ ∑ t ∈ Finset.Icc 1 k,
                ((2 : ℝ) ^ t)⁻¹ * (C ^ k * (potentialPhi v - potentialPhi (blockAvg fj v))) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
              have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
              have hpowC : C ^ k = C ^ t * C ^ (k - t) := by
                rw [← pow_add, Nat.add_sub_of_le htk]
              have hbound_t : (max 1 w : ℝ) ^ t * m ^ 2 ≤ ((2 : ℝ) ^ t)⁻¹ * C ^ t := by
                have hCt : C ^ t = (2 : ℝ) ^ t * (m ^ 2) ^ t * (max 1 w : ℝ) ^ t := by
                  dsimp [C]; rw [mul_pow, mul_pow]
                rw [hCt]
                have hinv : ((2 : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ t * (m ^ 2) ^ t * (max 1 w : ℝ) ^ t) =
                    (m ^ 2) ^ t * (max 1 w : ℝ) ^ t := by
                  field_simp
                rw [hinv, mul_comm ((max 1 w : ℝ) ^ t)]
                have hm_pow : m ^ 2 ≤ (m ^ 2) ^ t :=
                  le_self_pow₀ (by nlinarith) (by omega)
                exact mul_le_mul_of_nonneg_right hm_pow (by positivity)
              have hmul := mul_le_mul_of_nonneg_right hbound_t
                (mul_nonneg (pow_nonneg hC_pos.le (k - t)) hdrop0)
              have hlhs_eq :
                  (max 1 w : ℝ) ^ t *
                    (C ^ (k - t) * m ^ 2 * (potentialPhi v - potentialPhi (blockAvg fj v))) =
                  (max 1 w : ℝ) ^ t * m ^ 2 *
                    (C ^ (k - t) * (potentialPhi v - potentialPhi (blockAvg fj v))) := by
                ring
              have hrhs_eq :
                  ((2 : ℝ) ^ t)⁻¹ * C ^ t *
                    (C ^ (k - t) * (potentialPhi v - potentialPhi (blockAvg fj v))) =
                  ((2 : ℝ) ^ t)⁻¹ * (C ^ k * (potentialPhi v - potentialPhi (blockAvg fj v))) := by
                rw [hpowC]; ring
              linarith
          _ ≤ 1 * (C ^ k * (potentialPhi v - potentialPhi (blockAvg fj v))) := by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hC_pos.le k) hdrop0)
              -- Geometric sum `∑_{t=1}^k 2^(-t) = 1 - 2^(-k) ≤ 1`
              have hgeom :
                  ∀ r : ℕ, ∑ t ∈ Finset.Icc 1 r, ((2 : ℝ) ^ t)⁻¹ = 1 - ((2 : ℝ) ^ r)⁻¹ := by
                intro r
                induction r with
                | zero => simp
                | succ r ihr =>
                  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hIcc, Finset.sum_insert (by simp), ihr, pow_succ]
                  ring
              rw [hgeom k]
              linarith [inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
          _ = C ^ k * (potentialPhi v - potentialPhi (blockAvg fj v)) := one_mul _
      linarith

end Papers.arxiv_2506_01832
