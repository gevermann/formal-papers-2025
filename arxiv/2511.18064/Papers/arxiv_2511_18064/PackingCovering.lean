module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18064.Densities
public import Papers.arxiv_2511_18064.Witnesses

/-!
# Density, Packing, Covering, and Mensural Densities

This module formalizes Section 11 ("Density, packing and covering": Definitions 11.1 and 11.3,
Theorems 11.2 `\label{L}`, 11.4 `\label{l}`, and 11.5) and Section 12 ("Density and measure":
Definition 12.1 and Conjecture 12.3 with its sufficiency proof) of Sz. Gy. Révész and I. Z. Ruzsa,
*Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 1185–1272):

* **Section 11 (Density, packing and covering)**:
  * `Papers.arxiv_2511_18064.packingNumber`,
    `Papers.arxiv_2511_18064.packingNumber_le_card`,
    `Papers.arxiv_2511_18064.packingNumber_add_le`,
    `Papers.arxiv_2511_18064.uppermostDensity_mul_le_packingNumber`:
    **Definition 11.1** (packing multiplicity `p(k)` and its subadditivity and density lower
    bound).
  * `Papers.arxiv_2511_18064.tendsto_packingNumber_div`:
    **Theorem 11.2** (`\label{L}`, `lim_{k → ∞} p(k) / k = d*(A)`).
  * `Papers.arxiv_2511_18064.coveringNumber`,
    `Papers.arxiv_2511_18064.coveringNumber_add_packingNumber_compl`:
    **Definition 11.3** (covering multiplicity `c(k)` and complement duality
    `c_A(k) + p_{Aᶜ}(k) = k`).
  * `Papers.arxiv_2511_18064.tendsto_coveringNumber_div`:
    **Theorem 11.4** (`\label{l}`, `lim_{k → ∞} c(k) / k = d_*(A)`).
  * `Papers.arxiv_2511_18064.ceil_inv_lowestDensity_sub_le_floor_inv_uppermostDensity`,
    `Papers.arxiv_2511_18064.uppermostDensity_le_lowestDensity_sub`:
    **Theorem 11.5** (`⌈1 / d_*(A - A)⌉ ≤ ⌊1 / d*(A)⌋` and `d*(A) ≤ d_*(A - A)`).
* **Section 12 (Density and measure)**:
  * `Papers.arxiv_2511_18064.IsDiscreteProbMeasure`,
    `Papers.arxiv_2511_18064.IsMensuralUpperDensity`:
    **Definition 12.1** (mensural upper densities defined as `limsup` of sequences of probability
    measures on `G`).
  * `Papers.arxiv_2511_18064.SatisfiesMensuralShiftCond`,
    `Papers.arxiv_2511_18064.SatisfiesMensuralShiftCond.isUpperMean_limsup`,
    `Papers.arxiv_2511_18064.SatisfiesMensuralShiftCond.isMensuralUpperDensity`:
    **Conjecture 12.3** (`lim_{n → ∞} ∑_{x ∈ G} |μ_n(x) - μ_n(x + t)| = 0` for all `t ∈ G`) and the
    proof that this shift condition is sufficient to define an upper mean and a mensural upper
    density.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Pointwise Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Section 11: Definition 11.1 and Theorem 11.2 (Packing multiplicity) -/

/-- **Definition 11.1** (`banach-ruzsa-v4.tex` lines 1189–1192 and 1202–1209):
For `A ⊆ G` and `k : ℕ`, the packing multiplicity `packingNumber A k` (`p(k)`) is the
minimum over `t : Fin k → G` of the maximum overlap `sup_x ∑_{i} 1_A(x - t_i)` (equivalently,
the smallest integer `p` such that there exist `t_1, ..., t_k ∈ G` for which every `x ∈ G`
belongs to at most `p` of the translates `A + t_i`). -/
def packingNumber (A : Set G) (k : ℕ) : ℕ :=
  sInf {p : ℕ | ∃ t : Fin k → G, ∀ x : G, ∑ i : Fin k, indicator A (x - t i) ≤ (p : ℝ)}

theorem packingNumber_def (A : Set G) (k : ℕ) :
    packingNumber A k =
      sInf {p : ℕ | ∃ t : Fin k → G, ∀ x : G, ∑ i : Fin k, indicator A (x - t i) ≤ (p : ℝ)} := by
  rfl

private theorem packingSet_nonempty (A : Set G) (k : ℕ) :
    {p : ℕ | ∃ t : Fin k → G, ∀ x : G, ∑ i : Fin k, indicator A (x - t i) ≤ (p : ℝ)}.Nonempty := by
  refine ⟨k, fun _ ↦ 0, fun x ↦ ?_⟩
  calc
    (∑ i : Fin k, indicator A (x - 0)) ≤ ∑ _i : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ indicator_le_one A (x - 0)
    _ = (k : ℝ) := by simp

theorem exists_translate_sum_indicator_le_packingNumber (A : Set G) (k : ℕ) :
    ∃ t : Fin k → G, ∀ x : G, ∑ i : Fin k, indicator A (x - t i) ≤ (packingNumber A k : ℝ) :=
  Nat.sInf_mem (packingSet_nonempty A k)

theorem packingNumber_le_of_exists {A : Set G} {k p : ℕ} (t : Fin k → G)
    (ht : ∀ x : G, ∑ i : Fin k, indicator A (x - t i) ≤ (p : ℝ)) :
    packingNumber A k ≤ p :=
  Nat.sInf_le ⟨t, ht⟩

theorem packingNumber_le_card (A : Set G) (k : ℕ) : packingNumber A k ≤ k := by
  refine packingNumber_le_of_exists (fun _ ↦ 0) fun x ↦ ?_
  calc
    (∑ i : Fin k, indicator A (x - 0)) ≤ ∑ _i : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ indicator_le_one A (x - 0)
    _ = (k : ℝ) := by simp

@[simp]
theorem packingNumber_zero (A : Set G) : packingNumber A 0 = 0 :=
  Nat.eq_zero_of_le_zero (packingNumber_le_card A 0)

/-- Subadditivity of `packingNumber` (`banach-ruzsa-v4.tex` line 1200):
`p(k₁ + k₂) ≤ p(k₁) + p(k₂)`. -/
theorem packingNumber_add_le (A : Set G) (k₁ k₂ : ℕ) :
    packingNumber A (k₁ + k₂) ≤ packingNumber A k₁ + packingNumber A k₂ := by
  obtain ⟨t₁, ht₁⟩ := exists_translate_sum_indicator_le_packingNumber A k₁
  obtain ⟨t₂, ht₂⟩ := exists_translate_sum_indicator_le_packingNumber A k₂
  let t : Fin (k₁ + k₂) → G := Fin.append t₁ t₂
  refine packingNumber_le_of_exists t fun x ↦ ?_
  rw [Fin.sum_univ_add, Nat.cast_add]
  have h1 : (∑ i : Fin k₁, indicator A (x - t (Fin.castAdd k₂ i))) =
      ∑ i : Fin k₁, indicator A (x - t₁ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [t, Fin.append_left]
  have h2 : (∑ i : Fin k₂, indicator A (x - t (Fin.natAdd k₁ i))) =
      ∑ i : Fin k₂, indicator A (x - t₂ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [t, Fin.append_right]
  rw [h1, h2]
  exact add_le_add (ht₁ x) (ht₂ x)

theorem packingNumber_mul_le (A : Set G) (q m : ℕ) :
    packingNumber A (q * m) ≤ q * packingNumber A m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (packingNumber_add_le A (q * m) m).trans (Nat.add_le_add_right ih _)

/-- Lower bound `k * d*(A) ≤ p(k)` from the proof of **Theorem 11.2** (`banach-ruzsa-v4.tex`
lines 1202–1204). -/
theorem uppermostDensity_mul_le_packingNumber (A : Set G) (k : ℕ) :
    (k : ℝ) * uppermostDensity A ≤ (packingNumber A k : ℝ) := by
  obtain ⟨t, ht⟩ := exists_translate_sum_indicator_le_packingNumber A k
  let g : ℓ^∞(G, ℝ) := ∑ i : Fin k, (1 : ℝ) • translate (-t i) (indicator A)
  have hmean : uppermostMean g = (k : ℝ) * uppermostDensity A := by
    dsimp [g]
    rw [isUpperMean_uppermostMean.general_restricted_additivity_finset
      Finset.univ (fun _ : Fin k ↦ (1 : ℝ)) (fun i : Fin k ↦ -t i) (indicator A)
      (by simp)]
    simp [uppermostDensity_def]
  have hle : uppermostMean g ≤ (packingNumber A k : ℝ) := by
    calc
      uppermostMean g ≤ uppermostMean (const G (packingNumber A k : ℝ)) := by
        refine isUpperMean_uppermostMean.mono fun x ↦ ?_
        simp only [g, one_smul, lp.coeFn_sum, Finset.sum_apply,
          translate_apply, const_apply, ← sub_eq_add_neg]
        exact ht x
      _ = (packingNumber A k : ℝ) := isUpperMean_uppermostMean.norming _
  linarith

theorem uppermostDensity_le_packingNumber_div (A : Set G) {k : ℕ} (hk : 0 < k) :
    uppermostDensity A ≤ (packingNumber A k : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hk_pos, mul_comm]
  exact uppermostDensity_mul_le_packingNumber A k

/-- Upper bound `p(|B|) ≤ |B| * sup_t (1_A | B)(t)` for any nonempty finite set `B ⊆ G`, from the
proof of **Theorem 11.2** (`banach-ruzsa-v4.tex` lines 1206–1209). -/
theorem packingNumber_card_le_mul_supVal_bAverage (A : Set G) {B : Finset G} (hB : B.Nonempty) :
    (packingNumber A B.card : ℝ) ≤ (B.card : ℝ) * supVal (bAverage B (indicator A)) := by
  classical
  let e : Fin B.card ≃ B := B.equivFin.symm
  let t : Fin B.card → G := fun i ↦ -(e i : G)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hsum_eq : ∀ x : G,
      (∑ i : Fin B.card, indicator A (x - t i)) =
        ((B.filter (fun b ↦ b + x ∈ A)).card : ℝ) := fun x ↦ by
    have h1 : (∑ i : Fin B.card, indicator A (x - t i)) =
        ∑ b : B, indicator A ((b : G) + x) := by
      rw [← e.sum_comp (fun b : B ↦ indicator A ((b : G) + x))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [t]
      rw [sub_neg_eq_add, add_comm]
    rw [h1, Finset.sum_coe_sort B (fun b ↦ indicator A (b + x))]
    have h2 : (∑ b ∈ B, indicator A (b + x)) =
        ∑ b ∈ B, if b + x ∈ A then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : b + x ∈ A <;> simp [h]
    rw [h2, Finset.sum_boole]
  have hsum_bAvg : ∀ x : G,
      ((B.filter (fun b ↦ b + x ∈ A)).card : ℝ) =
        (B.card : ℝ) * bAverage B (indicator A) x := fun x ↦ by
    rw [bAverage_indicator_apply, mul_div_cancel₀ _ (ne_of_gt hB_pos)]
  set S : ℝ := (B.card : ℝ) * supVal (bAverage B (indicator A))
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty G)
    have h0 : 0 ≤ bAverage B (indicator A) x₀ := by
      rw [bAverage_indicator_apply]
      positivity
    exact mul_nonneg hB_pos.le (h0.trans (le_supVal (bAverage B (indicator A)) x₀))
  let p : ℕ := ⌊S⌋₊
  have hp_mem : ∀ x : G, ∑ i : Fin B.card, indicator A (x - t i) ≤ (p : ℝ) := fun x ↦ by
    rw [hsum_eq x]
    have hle : ((B.filter (fun b ↦ b + x ∈ A)).card : ℝ) ≤ S := by
      rw [hsum_bAvg x]
      exact mul_le_mul_of_nonneg_left (le_supVal (bAverage B (indicator A)) x) hB_pos.le
    exact_mod_cast Nat.le_floor hle
  have hple : packingNumber A B.card ≤ p := packingNumber_le_of_exists t hp_mem
  exact (Nat.cast_le.mpr hple).trans (Nat.floor_le hS_nonneg)

/-- **Theorem 11.2** (`\label{L}`, `banach-ruzsa-v4.tex` lines 1194–1210):
For every `A ⊆ G`, `lim_{k → ∞} p(k) / k = d*(A)`. -/
theorem tendsto_packingNumber_div (A : Set G) :
    Tendsto (fun k : ℕ ↦ (packingNumber A k : ℝ) / (k : ℝ)) atTop (𝓝 (uppermostDensity A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : (⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 (indicator A))) <
      uppermostDensity A + ε / 2 := by
    rw [← uppermostDensity_eq_iInf_supVal_bAverage]
    exact lt_add_of_pos_right _ (half_pos hε)
  have : Nonempty {B : Finset G // B.Nonempty} := ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩
  obtain ⟨⟨B, hB⟩, hB_lt⟩ := exists_lt_of_ciInf_lt hlt
  dsimp at hB_lt
  set m : ℕ := B.card
  have hm_pos : 0 < m := hB.card_pos
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hpm_le : (packingNumber A m : ℝ) / (m : ℝ) < uppermostDensity A + ε / 2 := by
    have h1 : (packingNumber A m : ℝ) / (m : ℝ) ≤ supVal (bAverage B (indicator A)) := by
      rw [div_le_iff₀ hm_real, mul_comm]
      exact packingNumber_card_le_mul_supVal_bAverage A hB
    exact h1.trans_lt hB_lt
  let N : ℕ := max 1 (⌈2 * (m : ℝ) / ε⌉₊ + 1)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by omega)
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_gt : 2 * (m : ℝ) / ε < (k : ℝ) := by
    have hk2 : ⌈2 * (m : ℝ) / ε⌉₊ + 1 ≤ k := (le_max_right 1 _).trans hk
    have hceil : 2 * (m : ℝ) / ε < (⌈2 * (m : ℝ) / ε⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil _).trans_lt (lt_add_one _)
    exact hceil.trans_le (by exact_mod_cast hk2)
  have hmk_lt : (m : ℝ) / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hk_real]
    have h1 : 2 * (m : ℝ) < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    linarith
  have hlow : uppermostDensity A ≤ (packingNumber A k : ℝ) / (k : ℝ) :=
    uppermostDensity_le_packingNumber_div A hk_pos
  have hdiv_bound :
      (packingNumber A k : ℝ) / (k : ℝ) ≤
        (packingNumber A m : ℝ) / (m : ℝ) + (m : ℝ) / (k : ℝ) := by
    have hnat : packingNumber A k ≤ (k / m) * packingNumber A m + m := by
      have hdecomp : (k / m) * m + k % m = k := Nat.div_add_mod' k m
      calc
        packingNumber A k = packingNumber A ((k / m) * m + k % m) := by rw [hdecomp]
        _ ≤ packingNumber A ((k / m) * m) + packingNumber A (k % m) :=
          packingNumber_add_le A _ _
        _ ≤ (k / m) * packingNumber A m + (k % m) :=
          Nat.add_le_add (packingNumber_mul_le A (k / m) m) (packingNumber_le_card A (k % m))
        _ ≤ (k / m) * packingNumber A m + m :=
          Nat.add_le_add_left (Nat.mod_lt k hm_pos).le _
    have hreal1 : (packingNumber A k : ℝ) ≤
        ((k / m : ℕ) : ℝ) * (packingNumber A m : ℝ) + (m : ℝ) := by
      exact_mod_cast hnat
    have hqm : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_real]
      exact_mod_cast Nat.div_mul_le_self k m
    have hreal2 : (packingNumber A k : ℝ) ≤
        ((k : ℝ) / (m : ℝ)) * (packingNumber A m : ℝ) + (m : ℝ) :=
      hreal1.trans (add_le_add_left (mul_le_mul_of_nonneg_right hqm (Nat.cast_nonneg _)) _)
    rw [div_le_iff₀ hk_real]
    calc
      (packingNumber A k : ℝ) ≤ ((k : ℝ) / (m : ℝ)) * (packingNumber A m : ℝ) + (m : ℝ) := hreal2
      _ = ((packingNumber A m : ℝ) / (m : ℝ) + (m : ℝ) / (k : ℝ)) * (k : ℝ) := by
        field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Section 11: Definition 11.3, Theorem 11.4, and Theorem 11.5 (Covering & difference sets) -/

/-- **Definition 11.3** (`banach-ruzsa-v4.tex` lines 1213–1216):
For `A ⊆ G` and `k : ℕ`, the covering multiplicity `coveringNumber A k` (`c(k)`) is the
largest integer `c ≤ k` such that there exist `t_1, ..., t_k ∈ G` for which every `x ∈ G`
is contained in at least `c` of the translates `A + t_i`. -/
def coveringNumber (A : Set G) (k : ℕ) : ℕ :=
  sSup {c : ℕ | c ≤ k ∧ ∃ t : Fin k → G, ∀ x : G, (c : ℝ) ≤ ∑ i : Fin k, indicator A (x - t i)}

theorem coveringNumber_def (A : Set G) (k : ℕ) :
    coveringNumber A k =
      sSup {c : ℕ | c ≤ k ∧
        ∃ t : Fin k → G, ∀ x : G, (c : ℝ) ≤ ∑ i : Fin k, indicator A (x - t i)} := by
  rfl

private theorem coveringSet_nonempty (A : Set G) (k : ℕ) :
    {c : ℕ | c ≤ k ∧
      ∃ t : Fin k → G, ∀ x : G, (c : ℝ) ≤ ∑ i : Fin k, indicator A (x - t i)}.Nonempty := by
  refine ⟨0, Nat.zero_le k, fun _ ↦ 0, fun x ↦ ?_⟩
  rw [Nat.cast_zero]
  exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg A (x - 0)

private theorem coveringSet_bddAbove (A : Set G) (k : ℕ) :
    BddAbove {c : ℕ | c ≤ k ∧
      ∃ t : Fin k → G, ∀ x : G, (c : ℝ) ≤ ∑ i : Fin k, indicator A (x - t i)} :=
  ⟨k, fun _ hc ↦ hc.1⟩

private theorem sum_indicator_add_compl (A : Set G) {k : ℕ} (t : Fin k → G) (x : G) :
    (∑ i : Fin k, indicator A (x - t i)) + (∑ i : Fin k, indicator Aᶜ (x - t i)) = (k : ℝ) := by
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin k, indicator A (x - t i) + indicator Aᶜ (x - t i) = 1 := fun i ↦ by
    rw [indicator_compl, lp.coeFn_sub, Pi.sub_apply, const_apply, add_sub_cancel]
  simp_rw [h1]
  simp

/-- Complement duality between `coveringNumber` and `packingNumber` (`banach-ruzsa-v4.tex`
line 1224): `c_A(k) = k - p_{Aᶜ}(k)`. -/
theorem coveringNumber_eq_sub_packingNumber_compl (A : Set G) (k : ℕ) :
    coveringNumber A k = k - packingNumber Aᶜ k := by
  apply le_antisymm
  · refine csSup_le (coveringSet_nonempty A k) ?_
    rintro c ⟨hck, t, ht⟩
    have hp : packingNumber Aᶜ k ≤ k - c := by
      refine packingNumber_le_of_exists t fun x ↦ ?_
      rw [Nat.cast_sub hck]
      linarith [ht x, sum_indicator_add_compl A t x]
    omega
  · obtain ⟨t, ht⟩ := exists_translate_sum_indicator_le_packingNumber Aᶜ k
    have hpk : packingNumber Aᶜ k ≤ k := packingNumber_le_card Aᶜ k
    refine le_csSup (coveringSet_bddAbove A k) ⟨Nat.sub_le k _, t, fun x ↦ ?_⟩
    rw [Nat.cast_sub hpk]
    linarith [ht x, sum_indicator_add_compl A t x]

/-- Complement duality `c_A(k) + p_{Aᶜ}(k) = k` (`banach-ruzsa-v4.tex` line 1224). -/
theorem coveringNumber_add_packingNumber_compl (A : Set G) (k : ℕ) :
    coveringNumber A k + packingNumber Aᶜ k = k := by
  rw [coveringNumber_eq_sub_packingNumber_compl]
  exact Nat.sub_add_cancel (packingNumber_le_card Aᶜ k)

theorem coveringNumber_le_card (A : Set G) (k : ℕ) : coveringNumber A k ≤ k := by
  rw [coveringNumber_eq_sub_packingNumber_compl]
  exact Nat.sub_le k _

/-- Conjugate identity between `lowestDensity` and `uppermostDensity`:
`d_*(A) = 1 - d*(Aᶜ)`. -/
theorem lowestDensity_eq_one_sub_uppermostDensity_compl (A : Set G) :
    lowestDensity A = 1 - uppermostDensity Aᶜ := by
  rw [lowestDensity_def, uppermostDensity_def, lowestMean_apply, indicator_compl]
  have heq : const G 1 - indicator A = -indicator A + const G 1 := by
    ext x; simp [sub_eq_add_neg, add_comm]
  rw [heq, uppermostMean_add_const]
  ring

/-- **Theorem 11.4** (`\label{l}`, `banach-ruzsa-v4.tex` lines 1218–1225):
For every `A ⊆ G`, `lim_{k → ∞} c(k) / k = d_*(A)`. -/
theorem tendsto_coveringNumber_div (A : Set G) :
    Tendsto (fun k : ℕ ↦ (coveringNumber A k : ℝ) / (k : ℝ)) atTop (𝓝 (lowestDensity A)) := by
  rw [lowestDensity_eq_one_sub_uppermostDensity_compl]
  have htend :
      Tendsto (fun k : ℕ ↦ 1 - (packingNumber Aᶜ k : ℝ) / (k : ℝ)) atTop
        (𝓝 (1 - uppermostDensity Aᶜ)) :=
    tendsto_const_nhds.sub (tendsto_packingNumber_div Aᶜ)
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (coveringNumber A k : ℝ) + (packingNumber Aᶜ k : ℝ) = (k : ℝ) := by
    exact_mod_cast coveringNumber_add_packingNumber_compl A k
  rw [sub_div' hk_ne, one_mul]
  congr 1
  linarith

private theorem mem_add_singleton_iff (A : Set G) (x t : G) :
    x ∈ A + ({t} : Set G) ↔ x - t ∈ A := by
  rw [Set.add_singleton, Set.mem_image]
  exact ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun h ↦ ⟨x - t, h, sub_add_cancel x t⟩⟩

private theorem sum_indicator_le_one_of_pairwise_disjoint {A : Set G} {k : ℕ} {t : Fin k → G}
    (hdisj : Pairwise fun i j : Fin k ↦ Disjoint (A + ({t i} : Set G)) (A + ({t j} : Set G)))
    (x : G) :
    ∑ i : Fin k, indicator A (x - t i) ≤ 1 := by
  classical
  by_cases hex : ∃ i : Fin k, x - t i ∈ A
  · obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k)), j ≠ i₀ → indicator A (x - t j) = 0 := by
      intro j _ hne
      have hnot : x - t j ∉ A := by
        intro hj
        have hxi₀ : x ∈ A + ({t i₀} : Set G) := (mem_add_singleton_iff A x (t i₀)).mpr hi₀
        have hxj : x ∈ A + ({t j} : Set G) := (mem_add_singleton_iff A x (t j)).mpr hj
        exact Set.disjoint_left.mp (hdisj hne.symm) hxi₀ hxj
      exact indicator_apply_of_notMem hnot
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) hzero, indicator_apply_of_mem hi₀]
  · push Not at hex
    have h0 : ∀ i : Fin k, indicator A (x - t i) = 0 :=
      fun i ↦ indicator_apply_of_notMem (hex i)
    simp_rw [h0]
    simp

/-- Maximal disjoint packing step from the proof of **Theorem 11.5** (`banach-ruzsa-v4.tex`
lines 1236–1241): if `d*(A) > 0`, the maximal number `k` of pairwise disjoint translates of `A`
satisfies `1 ≤ k`, `(k : ℝ) ≤ 1 / d*(A)`, and `1 / (k : ℝ) ≤ d_*(A - A)`. -/
private theorem exists_maximal_disjoint_translates_bounds {A : Set G}
    (hA : 0 < uppermostDensity A) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 1 / uppermostDensity A ∧ 1 / (k : ℝ) ≤ lowestDensity (A - A) := by
  let S : Set ℕ :=
    {k : ℕ | ∃ t : Fin k → G,
      Pairwise fun i j : Fin k ↦ Disjoint (A + ({t i} : Set G)) (A + ({t j} : Set G))}
  have h1_mem : 1 ∈ S := ⟨fun _ ↦ 0, fun i j hne ↦ (hne (Subsingleton.elim i j)).elim⟩
  have hS_real_bound : ∀ k ∈ S, (k : ℝ) ≤ 1 / uppermostDensity A := by
    rintro k ⟨t, hdisj⟩
    have hp : packingNumber A k ≤ 1 := by
      refine packingNumber_le_of_exists t fun x ↦ ?_
      simpa using sum_indicator_le_one_of_pairwise_disjoint hdisj x
    have hmul : (k : ℝ) * uppermostDensity A ≤ 1 :=
      (uppermostDensity_mul_le_packingNumber A k).trans (by exact_mod_cast hp)
    exact (le_div_iff₀ hA).mpr hmul
  have hS_bound : ∀ k ∈ S, k ≤ ⌊1 / uppermostDensity A⌋₊ :=
    fun k hk ↦ Nat.le_floor (hS_real_bound k hk)
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddAbove S := ⟨⌊1 / uppermostDensity A⌋₊, hS_bound⟩
  set k : ℕ := sSup S
  have hk_mem : k ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hk_ge_one : 1 ≤ k := le_csSup hS_bdd h1_mem
  have hk_succ_notMem : k + 1 ∉ S :=
    fun hmem ↦ Nat.not_succ_le_self k (le_csSup hS_bdd hmem)
  obtain ⟨t, hdisj⟩ := id hk_mem
  have hinter : ∀ x : G, ∃ i : Fin k, x - t i ∈ A - A := fun x ↦ by
    by_contra hnot
    push Not at hnot
    have hdisj_x : ∀ i : Fin k, Disjoint (A + ({x} : Set G)) (A + ({t i} : Set G)) := fun i ↦ by
      rw [Set.disjoint_left]
      intro y hyx hyti
      rw [mem_add_singleton_iff] at hyx hyti
      have hsub : x - t i ∈ A - A := by
        refine ⟨y - t i, hyti, y - x, hyx, ?_⟩
        change (y - t i) - (y - x) = x - t i
        abel
      exact hnot i hsub
    have hsucc_mem : k + 1 ∈ S := by
      refine ⟨Fin.cons x t, ?_⟩
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa using hdisj_x j
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using (hdisj_x i).symm
        | succ j =>
          have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.succ h)
          simpa using hdisj hij'
    exact hk_succ_notMem hsucc_mem
  have hsum_ge_one : ∀ x : G, (1 : ℝ) ≤ ∑ i : Fin k, indicator (A - A) (x - t i) := fun x ↦ by
    obtain ⟨i₀, hi₀⟩ := hinter x
    calc
      (1 : ℝ) = indicator (A - A) (x - t i₀) := (indicator_apply_of_mem hi₀).symm
      _ ≤ ∑ i : Fin k, indicator (A - A) (x - t i) :=
        Finset.single_le_sum (fun i _ ↦ indicator_nonneg (A - A) (x - t i)) (Finset.mem_univ i₀)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge_one
  let g : ℓ^∞(G, ℝ) := ∑ i : Fin k, (k : ℝ)⁻¹ • translate (-t i) (indicator (A - A))
  have hg_comb : IsConvexTranslateComb (indicator (A - A)) g := by
    rw [isConvexTranslateComb_iff]
    refine ⟨k, fun _ ↦ (k : ℝ)⁻¹, fun i ↦ -t i, fun _ ↦ by positivity, ?_, rfl⟩
    simp [mul_inv_cancel₀ (ne_of_gt hk_pos)]
  have hinf_ge : 1 / (k : ℝ) ≤ infVal g := by
    rw [le_infVal_iff]
    intro x
    simp only [g, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      translate_apply, ← sub_eq_add_neg, ← Finset.mul_sum]
    calc
      1 / (k : ℝ) = (k : ℝ)⁻¹ * 1 := one_div (k : ℝ) |>.trans (mul_one _).symm
      _ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, indicator (A - A) (x - t i) :=
        mul_le_mul_of_nonneg_left (hsum_ge_one x) (by positivity)
  have hlow_ge : 1 / (k : ℝ) ≤ lowestDensity (A - A) := by
    rw [lowestDensity_def]
    exact hinf_ge.trans (le_lowestMean_of_isConvexTranslateComb hg_comb)
  exact ⟨k, hk_ge_one, hS_real_bound k hk_mem, hlow_ge⟩

/-- **Theorem 11.5 (part 1)** (`banach-ruzsa-v4.tex` lines 1229–1241):
If `d*(A) > 0`, then `⌈1 / d_*(A - A)⌉₊ ≤ ⌊1 / d*(A)⌋₊`. -/
theorem ceil_inv_lowestDensity_sub_le_floor_inv_uppermostDensity {A : Set G}
    (hA : 0 < uppermostDensity A) :
    ⌈1 / lowestDensity (A - A)⌉₊ ≤ ⌊1 / uppermostDensity A⌋₊ := by
  obtain ⟨k, hk_ge_one, hk_le_inv, hlow_ge⟩ := exists_maximal_disjoint_translates_bounds hA
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge_one
  have hlow_pos : 0 < lowestDensity (A - A) := (div_pos zero_lt_one hk_pos).trans_le hlow_ge
  have hinv_le : 1 / lowestDensity (A - A) ≤ (k : ℝ) :=
    (div_le_iff₀ hlow_pos).mpr (((div_le_iff₀ hk_pos).mp hlow_ge).trans_eq (mul_comm _ _))
  exact (Nat.ceil_le.mpr hinv_le).trans (Nat.le_floor hk_le_inv)

/-- **Theorem 11.5 (part 2)** (`banach-ruzsa-v4.tex` lines 1233–1241):
For every `A ⊆ G`, `d*(A) ≤ d_*(A - A)`. -/
theorem uppermostDensity_le_lowestDensity_sub (A : Set G) :
    uppermostDensity A ≤ lowestDensity (A - A) := by
  have hd_nonneg : 0 ≤ uppermostDensity A := by
    rw [uppermostDensity_def]
    exact isUpperMean_uppermostMean.nonneg_of_nonneg (indicator_nonneg A)
  rcases eq_or_lt_of_le hd_nonneg with hd_zero | hA_pos
  · rw [← hd_zero, lowestDensity_def, ← (isLowerMean_lowestMean (G := G)).norming 0]
    exact isLowerMean_lowestMean.mono fun x ↦ by rw [const_apply]; exact indicator_nonneg (A - A) x
  · obtain ⟨k, hk_ge_one, hk_le_inv, hlow_ge⟩ := exists_maximal_disjoint_translates_bounds hA_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge_one
    have hmul : uppermostDensity A * (k : ℝ) ≤ 1 := by
      linarith [(le_div_iff₀ hA_pos).mp hk_le_inv]
    have hd_le_inv : uppermostDensity A ≤ 1 / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hmul
    exact hd_le_inv.trans hlow_ge

/-! ### Section 12: Density and measure (Definition 12.1 and Conjecture 12.3) -/

/-- A discrete probability mass function on `G`: `0 ≤ μ x`, `Summable μ`, and `∑' x, μ x = 1`
(`banach-ruzsa-v4.tex` lines 1248–1265). -/
structure IsDiscreteProbMeasure (μ : G → ℝ) : Prop where
  nonneg : ∀ x : G, 0 ≤ μ x
  summable : Summable μ
  tsum_eq_one : ∑' x : G, μ x = 1

omit [AddCommGroup G] in
theorem isDiscreteProbMeasure_iff {μ : G → ℝ} :
    IsDiscreteProbMeasure μ ↔
      (∀ x : G, 0 ≤ μ x) ∧ Summable μ ∧ ∑' x : G, μ x = 1 :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsDiscreteProbMeasure

variable {μ : G → ℝ} (hμ : IsDiscreteProbMeasure μ)

include hμ

omit [AddCommGroup G] in
theorem summable_abs_mul (f : ℓ^∞(G, ℝ)) : Summable (fun x : G ↦ |μ x * f x|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) (hμ.summable.mul_right ‖f‖)
  rw [abs_mul, abs_of_nonneg (hμ.nonneg x)]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f x) (hμ.nonneg x)

omit [AddCommGroup G] in
theorem summable_mul (f : ℓ^∞(G, ℝ)) : Summable (fun x : G ↦ μ x * f x) :=
  (hμ.summable_abs_mul f).of_abs

omit [AddCommGroup G] in
theorem tsum_mul_const (c : ℝ) : (∑' x : G, μ x * const G c x) = c := by
  simp [tsum_mul_right, hμ.tsum_eq_one]

omit [AddCommGroup G] in
theorem tsum_mul_mono {f g : ℓ^∞(G, ℝ)} (hfg : ∀ x : G, f x ≤ g x) :
    (∑' x : G, μ x * f x) ≤ ∑' x : G, μ x * g x :=
  (hμ.summable_mul f).tsum_le_tsum
    (fun x ↦ mul_le_mul_of_nonneg_left (hfg x) (hμ.nonneg x)) (hμ.summable_mul g)

omit [AddCommGroup G] in
theorem abs_tsum_mul_le_norm (f : ℓ^∞(G, ℝ)) : |∑' x : G, μ x * f x| ≤ ‖f‖ := by
  rw [abs_le]
  constructor
  · rw [← hμ.tsum_mul_const (-‖f‖)]
    exact hμ.tsum_mul_mono fun x ↦ by rw [const_apply]; exact neg_norm_le_apply f x
  · rw [← hμ.tsum_mul_const ‖f‖]
    exact hμ.tsum_mul_mono fun x ↦ by rw [const_apply]; exact apply_le_norm f x

omit [AddCommGroup G] in
theorem tsum_mul_add (f g : ℓ^∞(G, ℝ)) :
    (∑' x : G, μ x * (f + g) x) = (∑' x : G, μ x * f x) + (∑' x : G, μ x * g x) := by
  have heq : (fun x : G ↦ μ x * (f + g) x) = fun x : G ↦ μ x * f x + μ x * g x := by
    ext x
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  rw [heq, (hμ.summable_mul f).tsum_add (hμ.summable_mul g)]

omit [AddCommGroup G] hμ in
theorem tsum_mul_smul (c : ℝ) (f : ℓ^∞(G, ℝ)) :
    (∑' x : G, μ x * (c • f) x) = c * ∑' x : G, μ x * f x := by
  have heq : (fun x : G ↦ μ x * (c • f) x) = fun x : G ↦ c * (μ x * f x) := by
    ext x
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [heq, tsum_mul_left]

end IsDiscreteProbMeasure

/-- **Definition 12.1** (`banach-ruzsa-v4.tex` lines 1248–1252):
An upper density `dbar` is *mensural* if there is a sequence `μ : ℕ → G → ℝ` of discrete
probability measures on `G` such that `dbar A = limsup_{n → ∞} ∑' x, μ n x * indicator A x` for
all `A ⊆ G`. -/
def IsMensuralUpperDensity (dbar : Set G → ℝ) : Prop :=
  IsUpperDensity dbar ∧
    ∃ μ : ℕ → G → ℝ, (∀ n, IsDiscreteProbMeasure (μ n)) ∧
      ∀ A : Set G, dbar A = Filter.limsup (fun n ↦ ∑' x : G, μ n x * indicator A x) atTop

theorem isMensuralUpperDensity_def (dbar : Set G → ℝ) :
    IsMensuralUpperDensity dbar =
      (IsUpperDensity dbar ∧
        ∃ μ : ℕ → G → ℝ, (∀ n, IsDiscreteProbMeasure (μ n)) ∧
          ∀ A : Set G,
            dbar A = Filter.limsup (fun n ↦ ∑' x : G, μ n x * indicator A x) atTop) := by
  rfl

@[simp]
theorem isMensuralUpperDensity_iff {dbar : Set G → ℝ} :
    IsMensuralUpperDensity dbar ↔
      IsUpperDensity dbar ∧
        ∃ μ : ℕ → G → ℝ, (∀ n, IsDiscreteProbMeasure (μ n)) ∧
          ∀ A : Set G,
            dbar A = Filter.limsup (fun n ↦ ∑' x : G, μ n x * indicator A x) atTop :=
  Iff.rfl

/-- The shift-invariance condition of **Conjecture 12.3** (`banach-ruzsa-v4.tex`
lines 1259–1263): `lim_{n → ∞} ∑_{x ∈ G} |μ_n(x) - μ_n(x + t)| = 0` for all `t ∈ G`. -/
def SatisfiesMensuralShiftCond (μ : ℕ → G → ℝ) : Prop :=
  (∀ n : ℕ, IsDiscreteProbMeasure (μ n)) ∧
    ∀ t : G, Tendsto (fun n : ℕ ↦ ∑' x : G, |μ n x - μ n (x + t)|) atTop (𝓝 0)

theorem satisfiesMensuralShiftCond_def (μ : ℕ → G → ℝ) :
    SatisfiesMensuralShiftCond μ =
      ((∀ n : ℕ, IsDiscreteProbMeasure (μ n)) ∧
        ∀ t : G, Tendsto (fun n : ℕ ↦ ∑' x : G, |μ n x - μ n (x + t)|) atTop (𝓝 0)) := by
  rfl

@[simp]
theorem satisfiesMensuralShiftCond_iff {μ : ℕ → G → ℝ} :
    SatisfiesMensuralShiftCond μ ↔
      (∀ n : ℕ, IsDiscreteProbMeasure (μ n)) ∧
        ∀ t : G, Tendsto (fun n : ℕ ↦ ∑' x : G, |μ n x - μ n (x + t)|) atTop (𝓝 0) :=
  Iff.rfl

private theorem limsupSet_nonempty {u : ℕ → ℝ} {M : ℝ} (hu : ∀ n : ℕ, |u n| ≤ M) :
    {a : ℝ | ∀ᶠ n in atTop, u n ≤ a}.Nonempty :=
  ⟨M, Eventually.of_forall fun n ↦ (le_abs_self (u n)).trans (hu n)⟩

private theorem limsupSet_bddBelow {u : ℕ → ℝ} {M : ℝ} (hu : ∀ n : ℕ, |u n| ≤ M) :
    BddBelow {a : ℝ | ∀ᶠ n in atTop, u n ≤ a} := by
  refine ⟨-M, fun a ha ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  exact (neg_le_of_abs_le (hu N)).trans (hN N le_rfl)

private theorem limsup_mono_of_abs_le {u v : ℕ → ℝ} {Mu Mv : ℝ}
    (hu : ∀ n, |u n| ≤ Mu) (hv : ∀ n, |v n| ≤ Mv) (huv : ∀ n, u n ≤ v n) :
    Filter.limsup u atTop ≤ Filter.limsup v atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact csInf_le_csInf (limsupSet_bddBelow hu) (limsupSet_nonempty hv)
    fun a ha ↦ ha.mono fun n hn ↦ (huv n).trans hn

private theorem limsup_add_le_of_abs_le {u v : ℕ → ℝ} {Mu Mv : ℝ}
    (hu : ∀ n, |u n| ≤ Mu) (hv : ∀ n, |v n| ≤ Mv) :
    Filter.limsup (fun n ↦ u n + v n) atTop ≤ Filter.limsup u atTop + Filter.limsup v atTop := by
  have huv : ∀ n, |u n + v n| ≤ Mu + Mv :=
    fun n ↦ (abs_add_le _ _).trans (add_le_add (hu n) (hv n))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [Filter.limsup_eq]
  obtain ⟨a, ha, ha_lt⟩ :=
    exists_lt_of_csInf_lt (limsupSet_nonempty hu) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨b, hb, hb_lt⟩ :=
    exists_lt_of_csInf_lt (limsupSet_nonempty hv) (lt_add_of_pos_right _ (half_pos hε))
  have hab : a + b ∈ {c : ℝ | ∀ᶠ n in atTop, u n + v n ≤ c} :=
    ha.mp (hb.mono fun n hbn han ↦ add_le_add han hbn)
  have hle : sInf {c : ℝ | ∀ᶠ n in atTop, u n + v n ≤ c} ≤ a + b :=
    csInf_le (limsupSet_bddBelow huv) hab
  rw [← Filter.limsup_eq] at ha_lt hb_lt
  linarith

private theorem limsup_const_mul_le_of_pos {u : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, |u n| ≤ M) {c : ℝ} (hc : 0 < c) :
    Filter.limsup (fun n ↦ c * u n) atTop ≤ c * Filter.limsup u atTop := by
  have hcu : ∀ n, |c * u n| ≤ c * M := fun n ↦ by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hu n) hc.le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, ha, ha_lt⟩ :=
    exists_lt_of_csInf_lt (limsupSet_nonempty hu) (lt_add_of_pos_right _ (div_pos hε hc))
  have hca : c * a ∈ {b : ℝ | ∀ᶠ n in atTop, c * u n ≤ b} :=
    ha.mono fun n hn ↦ mul_le_mul_of_nonneg_left hn hc.le
  have hle : Filter.limsup (fun n ↦ c * u n) atTop ≤ c * a := by
    rw [Filter.limsup_eq]
    exact csInf_le (limsupSet_bddBelow hcu) hca
  rw [← Filter.limsup_eq] at ha_lt
  have hmul_lt : c * a < c * Filter.limsup u atTop + ε := by
    calc
      c * a < c * (Filter.limsup u atTop + ε / c) := mul_lt_mul_of_pos_left ha_lt hc
      _ = c * Filter.limsup u atTop + ε := by rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc)]
  linarith

private theorem limsup_const_mul_of_nonneg {u : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, |u n| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    Filter.limsup (fun n ↦ c * u n) atTop = c * Filter.limsup u atTop := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Filter.limsup_const]
  · apply le_antisymm (limsup_const_mul_le_of_pos hu hc_pos)
    have hcu : ∀ n, |c * u n| ≤ c * M := fun n ↦ by
      rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (hu n) hc_pos.le
    have h1 := limsup_const_mul_le_of_pos hcu (inv_pos.mpr hc_pos)
    have heq : (fun n ↦ c⁻¹ * (c * u n)) = u := by
      ext n
      rw [inv_mul_cancel_left₀ (ne_of_gt hc_pos)]
    rw [heq] at h1
    calc
      c * Filter.limsup u atTop ≤ c * (c⁻¹ * Filter.limsup (fun n ↦ c * u n) atTop) :=
        mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = Filter.limsup (fun n ↦ c * u n) atTop :=
        mul_inv_cancel_left₀ (ne_of_gt hc_pos) _

private theorem limsup_eq_zero_of_tendsto_zero {u : ℕ → ℝ} {M : ℝ}
    (hu : ∀ n, |u n| ≤ M) (ht : Tendsto u atTop (𝓝 0)) :
    Filter.limsup u atTop = 0 := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add, Filter.limsup_eq]
    have hmem : ε ∈ {a : ℝ | ∀ᶠ n in atTop, u n ≤ a} := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self (u n)).trans hdist.le
    exact csInf_le (limsupSet_bddBelow hu) hmem
  · rw [Filter.limsup_eq]
    refine le_csInf (limsupSet_nonempty hu) fun a ha ↦ ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ha
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht (-a) (by linarith)
    let N := max N₁ N₂
    have h1 : u N ≤ a := hN₁ N (le_max_left _ _)
    have h2 : |u N| < -a := by
      simpa [Real.dist_eq] using hN₂ N (le_max_right _ _)
    have h3 : a < u N := by linarith [neg_le_abs (u N)]
    linarith

private theorem abs_tsum_mul_sub_translate_le {μ : G → ℝ} (hμ : IsDiscreteProbMeasure μ)
    (f : ℓ^∞(G, ℝ)) (t : G) :
    |∑' x : G, μ x * (f - translate t f) x| ≤ (∑' x : G, |μ x - μ (x + t)|) * ‖f‖ := by
  have hsum_shift : Summable (fun x : G ↦ μ (x + t)) :=
    (Equiv.addRight t).summable_iff.mpr hμ.summable
  have hsum_abs_diff : Summable (fun x : G ↦ |μ x - μ (x + t)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
      (hμ.summable.add hsum_shift)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hμ.nonneg x), abs_of_nonneg (hμ.nonneg (x + t))]
  have hsum_shift_mul : Summable (fun x : G ↦ μ (x + t) * f (x + t)) :=
    (Equiv.addRight t).summable_iff.mpr (hμ.summable_mul f)
  have htsum_shift_eq : (∑' x : G, μ x * f x) = ∑' x : G, μ (x + t) * f (x + t) :=
    ((Equiv.addRight t).tsum_eq (fun x : G ↦ μ x * f x)).symm
  have hsub_eq :
      (∑' x : G, μ x * (f - translate t f) x) =
        ∑' x : G, (μ (x + t) - μ x) * f (x + t) := by
    have h1 : (fun x : G ↦ μ x * (f - translate t f) x) =
        fun x : G ↦ μ x * f x - μ x * (translate t f) x := by
      ext x
      rw [lp.coeFn_sub, Pi.sub_apply, mul_sub]
    rw [h1, (hμ.summable_mul f).tsum_sub (hμ.summable_mul (translate t f)), htsum_shift_eq]
    have h2 : (fun x : G ↦ (μ (x + t) - μ x) * f (x + t)) =
        fun x : G ↦ μ (x + t) * f (x + t) - μ x * (translate t f) x := by
      ext x
      rw [translate_apply, sub_mul]
    rw [h2, hsum_shift_mul.tsum_sub (hμ.summable_mul (translate t f))]
  have hsum_abs_prod : Summable (fun x : G ↦ |(μ (x + t) - μ x) * f (x + t)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
      (hsum_abs_diff.mul_right ‖f‖)
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t)) (abs_nonneg _)
  have hsum_prod : Summable (fun x : G ↦ (μ (x + t) - μ x) * f (x + t)) :=
    hsum_abs_prod.of_abs
  rw [hsub_eq, abs_le]
  have hle_pos :
      (∑' x : G, (μ (x + t) - μ x) * f (x + t)) ≤ (∑' x : G, |μ x - μ (x + t)|) * ‖f‖ := by
    rw [← tsum_mul_right]
    refine hsum_prod.tsum_le_tsum (fun x ↦ ?_) (hsum_abs_diff.mul_right ‖f‖)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t)) (abs_nonneg _)
  have hle_neg :
      -((∑' x : G, |μ x - μ (x + t)|) * ‖f‖) ≤ ∑' x : G, (μ (x + t) - μ x) * f (x + t) := by
    rw [← neg_mul, ← tsum_neg, ← tsum_mul_right]
    refine (hsum_abs_diff.neg.mul_right ‖f‖).tsum_le_tsum (fun x ↦ ?_) hsum_prod
    have h1 : |(μ (x + t) - μ x) * f (x + t)| ≤ |μ x - μ (x + t)| * ‖f‖ := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f (x + t)) (abs_nonneg _)
    linarith [neg_le_of_abs_le h1]
  exact ⟨hle_neg, hle_pos⟩

/-- Sufficiency of the shift condition of **Conjecture 12.3** (`banach-ruzsa-v4.tex` line 1265):
if `μ : ℕ → G → ℝ` satisfies `SatisfiesMensuralShiftCond μ`, then
`f ↦ limsup_{n → ∞} ∑' x, μ n x * f x` is an upper mean on `ℓ^∞(G, ℝ)`. -/
theorem SatisfiesMensuralShiftCond.isUpperMean_limsup {μ : ℕ → G → ℝ}
    (hμ : SatisfiesMensuralShiftCond μ) :
    IsUpperMean (fun f : ℓ^∞(G, ℝ) ↦ Filter.limsup (fun n : ℕ ↦ ∑' x : G, μ n x * f x) atTop) := by
  rw [isUpperMean_iff_restricted_subtractivity]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp_rw [(hμ.1 _).tsum_mul_const c, Filter.limsup_const]
  · intro f g hfg
    exact limsup_mono_of_abs_le
      (fun n ↦ (hμ.1 n).abs_tsum_mul_le_norm f)
      (fun n ↦ (hμ.1 n).abs_tsum_mul_le_norm g)
      (fun n ↦ (hμ.1 n).tsum_mul_mono hfg)
  · intro c g hc
    simp_rw [IsDiscreteProbMeasure.tsum_mul_smul (μ := μ _) c g]
    exact limsup_const_mul_of_nonneg (fun n ↦ (hμ.1 n).abs_tsum_mul_le_norm g) hc
  · intro f t
    refine limsup_eq_zero_of_tendsto_zero
      (fun n ↦ (hμ.1 n).abs_tsum_mul_le_norm (f - translate t f)) ?_
    have htend :
        Tendsto (fun n : ℕ ↦ (∑' x : G, |μ n x - μ n (x + t)|) * ‖f‖) atTop (𝓝 0) := by
      simpa using (hμ.2 t).mul_const ‖f‖
    exact squeeze_zero_norm
      (fun n ↦ by
        rw [Real.norm_eq_abs]
        exact abs_tsum_mul_sub_translate_le (hμ.1 n) f t) htend
  · intro f g
    simp_rw [(hμ.1 _).tsum_mul_add f g]
    exact limsup_add_le_of_abs_le
      (fun n ↦ (hμ.1 n).abs_tsum_mul_le_norm f)
      (fun n ↦ (hμ.1 n).abs_tsum_mul_le_norm g)

/-- Sufficiency of the shift condition of **Conjecture 12.3** (`banach-ruzsa-v4.tex` line 1265):
if `μ : ℕ → G → ℝ` satisfies `SatisfiesMensuralShiftCond μ`, then
`A ↦ limsup_{n → ∞} ∑' x, μ n x * indicator A x` is a mensural upper density on `G`. -/
theorem SatisfiesMensuralShiftCond.isMensuralUpperDensity {μ : ℕ → G → ℝ}
    (hμ : SatisfiesMensuralShiftCond μ) :
    IsMensuralUpperDensity
      (fun A : Set G ↦ Filter.limsup (fun n : ℕ ↦ ∑' x : G, μ n x * indicator A x) atTop) := by
  refine ⟨?_, μ, hμ.1, fun _ ↦ rfl⟩
  rw [isUpperDensity_iff]
  exact ⟨_, hμ.isUpperMean_limsup, by ext A; rw [inducedUpperDensity_apply]⟩

end Papers.arxiv_2511_18064
