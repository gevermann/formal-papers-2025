module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.MiddleLayer

/-!
# Signed Middle Layer `V₀^{±}` and Greedy Pair Construction (`arXiv:2512.03273`, Section 4)

This module formalizes the real signed middle layer `V₀^{±}` and the greedy construction of
`(∼)`-distinct pairs `(vp i j, vm i j)` satisfying `vp i j - vm i j = 2 • (e₀ - eᵢ)` from the
proof of Lemma `lem:PV0ball` in Section 4 of Imre Bárány and Jeck Lim, *"Balancing games on
unbounded sets"* (`arXiv:2512.03273`).

## Main declarations

- `Papers.arxiv_2512_03273.middleLayerPmVectors`,
  `Papers.arxiv_2512_03273.mem_middleLayerPmVectors_iff`,
  `Papers.arxiv_2512_03273.middleLayerPmVectors_subset_lattice`.
- `Papers.arxiv_2512_03273.IsPmDistinct`,
  `Papers.arxiv_2512_03273.isPmDistinct_iff`,
  `Papers.arxiv_2512_03273.IsPmDistinct.symm`.
- `Papers.arxiv_2512_03273.exists_greedy_pm_system`.

## Source correspondence

Formalizes `V₀^{±}`, `(∼)`-distinctness (`u ≠ ±v`), and the greedy pair selection step of
`\label{lem:PV0ball}` (`main.tex:416-428`) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset

/-- The real signed middle layer `V₀^{±} = {v ∈ {-1, 1}^n | ∑ i, v i = 0}` in `Fin n → ℝ`. -/
noncomputable def middleLayerPmVectors (n : ℕ) : Finset (Fin n → ℝ) :=
  (middleLayerPmInt n).map
    ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩

/-- Definitional unfolding of `middleLayerPmVectors`. -/
theorem middleLayerPmVectors_def (n : ℕ) :
    middleLayerPmVectors n = (middleLayerPmInt n).map
      ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩ := by
  rfl

/-- Membership characterization for `middleLayerPmVectors`. -/
@[simp, grind =]
theorem mem_middleLayerPmVectors_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ middleLayerPmVectors n ↔ (∀ i, v i = 1 ∨ v i = -1) ∧ ∑ i, v i = 0 := by
  classical
  simp only [middleLayerPmVectors_def, Finset.mem_map, mem_middleLayerPmInt_iff]
  constructor
  · rintro ⟨u, ⟨hu1, husum⟩, huv⟩
    change (fun i ↦ (u i : ℝ)) = v at huv; subst huv
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases hu1 i with hi | hi <;> [left; right] <;> simp [hi]
    · have : ((∑ i : Fin n, u i : ℤ) : ℝ) = 0 := by exact_mod_cast husum
      simpa using this
  · rintro ⟨hv1, hvsum⟩
    have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
    refine ⟨fun i ↦ if v i = 1 then 1 else -1, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · dsimp only; split_ifs <;> simp
    · have hcast : ((∑ i : Fin n, (if v i = 1 then (1 : ℤ) else -1) : ℤ) : ℝ) = 0 := by
        simpa [← hvsum] using Finset.sum_congr rfl fun i _ ↦ by
          rcases hv1 i with hi | hi <;> simp [hi, hm1]
      exact_mod_cast hcast
    · ext i; change ((if v i = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = v i
      rcases hv1 i with hi | hi <;> simp [hi, hm1]

/-- Every element of `middleLayerPmVectors n` belongs to `middleLayerLattice n`. -/
theorem middleLayerPmVectors_subset_lattice {n : ℕ} (he : Even n) (hn : 2 ≤ n) :
    (middleLayerPmVectors n : Set (Fin n → ℝ)) ⊆ middleLayerLattice n := by
  intro v hv
  rcases mem_middleLayerPmVectors_iff.mp hv with ⟨hv1, hvsum⟩
  change v ∈ middleLayerLattice n
  rw [mem_middleLayerLattice_iff he hn]
  have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
  refine ⟨fun i ↦ if v i = 1 then 1 else -1, fun i ↦ ?_, ?_, fun i j ↦ ?_⟩
  · rcases hv1 i with hi | hi <;> simp [hi, hm1]
  · have hcast : ((∑ i : Fin n, (if v i = 1 then (1 : ℤ) else -1) : ℤ) : ℝ) = 0 := by
      simpa [← hvsum] using Finset.sum_congr rfl fun i _ ↦ by
        rcases hv1 i with hi | hi <;> simp [hi, hm1]
    exact_mod_cast hcast
  · dsimp only; split_ifs <;> decide

/-- Two vectors `u, v : Fin n → ℝ` are `(∼)`-distinct if `u ≠ v` and `u ≠ -v`. -/
def IsPmDistinct {n : ℕ} (u v : Fin n → ℝ) : Prop :=
  u ≠ v ∧ u ≠ -v

/-- Definitional unfolding of `IsPmDistinct`. -/
theorem isPmDistinct_def {n : ℕ} (u v : Fin n → ℝ) :
    IsPmDistinct u v = (u ≠ v ∧ u ≠ -v) := by rfl

/-- Characterization of `IsPmDistinct`. -/
@[simp]
theorem isPmDistinct_iff {n : ℕ} {u v : Fin n → ℝ} :
    IsPmDistinct u v ↔ u ≠ v ∧ u ≠ -v := Iff.rfl

/-- `(∼)`-distinctness is symmetric. -/
theorem IsPmDistinct.symm {n : ℕ} {u v : Fin n → ℝ} (h : IsPmDistinct u v) :
    IsPmDistinct v u := by
  rw [isPmDistinct_iff] at h ⊢
  exact ⟨h.1.symm, fun hvu ↦ h.2 (by rw [hvu, neg_neg])⟩

private lemma exists_pm_pair_avoiding {n : ℕ} (he : Even n) (hn : 4 ≤ n)
    (i : Fin n) (hi : i ≠ ⟨0, by omega⟩) (A : Finset (Fin n → ℝ))
    (hA : 2 * A.card < Nat.choose (n - 2) ((n - 2) / 2)) :
    ∃ vp vm : Fin n → ℝ,
      vp ∈ middleLayerPmVectors n ∧ vm ∈ middleLayerPmVectors n ∧
      IsPmDistinct vp vm ∧ (∀ a ∈ A, IsPmDistinct vp a ∧ IsPmDistinct vm a) ∧
      vp - vm = (2 : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i 1) : Fin n → ℝ) := by
  classical
  have hi' : (⟨0, by omega⟩ : Fin n) ≠ i := hi.symm
  let I : Finset (Fin n) := (Finset.univ.erase i).erase ⟨0, by omega⟩
  have hIcard : I.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi', Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  let P := I.powersetCard ((n - 2) / 2)
  let mkV : ℝ → ℝ → Finset (Fin n) → (Fin n → ℝ) := fun c₀ ci S k ↦
    if k = ⟨0, by omega⟩ then c₀ else if k = i then ci else if k ∈ S then 1 else -1
  let cand := mkV 1 (-1)
  let flipCand := mkV (-1) 1
  let bad : Finset (Fin n → ℝ) := A ∪ A.image Neg.neg
  have hbad_card : bad.card ≤ 2 * A.card :=
    (Finset.card_union_le A (A.image Neg.neg)).trans
      (by have : (A.image Neg.neg).card ≤ A.card := Finset.card_image_le; omega)
  have hmkV_inj : ∀ c₀ ci, ∀ S₁ ∈ P, ∀ S₂ ∈ P, mkV c₀ ci S₁ = mkV c₀ ci S₂ → S₁ = S₂ := by
    intro c₀ ci S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    ext k
    by_cases hkI : k ∈ I
    · have hk0 : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hkI).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkI).2).1
      have hfv := congrFun hEq k
      simp only [mkV, hk0, hki, ↓reduceIte] at hfv
      by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2] at hfv <;>
        [exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩; norm_num at hfv; norm_num at hfv;
         exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩]
    · exact ⟨fun h ↦ absurd (hS₁.1 h) hkI, fun h ↦ absurd (hS₂.1 h) hkI⟩
  let fPos : (Fin n → ℝ) → (Fin n → ℝ) := fun a ↦ if a ⟨0, by omega⟩ = 1 then a else -a
  let fNeg : (Fin n → ℝ) → (Fin n → ℝ) := fun a ↦ if a ⟨0, by omega⟩ = -1 then a else -a
  have hcand_bad_sub : ∀ {S : Finset (Fin n)}, cand S ∈ bad → cand S ∈ A.image fPos := by
    intro S hS
    have h0 : cand S ⟨0, by omega⟩ = 1 := by simp [cand, mkV]
    simp only [bad, Finset.mem_union, Finset.mem_image] at hS
    rcases hS with hA' | ⟨a, ha, haeq⟩
    · exact Finset.mem_image.mpr ⟨cand S, hA', by simp [fPos, h0]⟩
    · refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have ha0 : a ⟨0, by omega⟩ = -1 := by
        have := congrFun haeq ⟨0, by omega⟩
        rw [Pi.neg_apply, h0] at this; linarith
      have hne1 : a ⟨0, by omega⟩ ≠ 1 := by rw [ha0]; norm_num
      simp [fPos, hne1, haeq]
  have hflip_bad_sub : ∀ {S : Finset (Fin n)},
      flipCand S ∈ bad → flipCand S ∈ A.image fNeg := by
    intro S hS
    have h0 : flipCand S ⟨0, by omega⟩ = -1 := by simp [flipCand, mkV]
    simp only [bad, Finset.mem_union, Finset.mem_image] at hS
    rcases hS with hA' | ⟨a, ha, haeq⟩
    · exact Finset.mem_image.mpr ⟨flipCand S, hA', by simp [fNeg, h0]⟩
    · refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have ha0 : a ⟨0, by omega⟩ = 1 := by
        have := congrFun haeq ⟨0, by omega⟩
        rw [Pi.neg_apply, h0] at this; linarith
      have hne_m1 : a ⟨0, by omega⟩ ≠ -1 := by rw [ha0]; norm_num
      simp [fNeg, hne_m1, haeq]
  have hcand_le : (P.filter fun S ↦ cand S ∈ bad).card ≤ A.card := by
    refine (Finset.card_le_card_of_injOn cand
      (fun _ hS ↦ hcand_bad_sub (Finset.mem_filter.mp hS).2)
      (fun _ h₁ _ h₂ ↦ hmkV_inj 1 (-1) _ (Finset.mem_filter.mp h₁).1 _
        (Finset.mem_filter.mp h₂).1)).trans Finset.card_image_le
  have hflip_le : (P.filter fun S ↦ flipCand S ∈ bad).card ≤ A.card := by
    refine (Finset.card_le_card_of_injOn flipCand
      (fun _ hS ↦ hflip_bad_sub (Finset.mem_filter.mp hS).2)
      (fun _ h₁ _ h₂ ↦ hmkV_inj (-1) 1 _ (Finset.mem_filter.mp h₁).1 _
        (Finset.mem_filter.mp h₂).1)).trans Finset.card_image_le
  let goodS := P.filter fun S ↦ cand S ∉ bad ∧ flipCand S ∉ bad
  have hne : goodS.Nonempty := by
    rw [← Finset.card_pos]
    have hPsub : P ⊆ goodS ∪ (P.filter fun S ↦ cand S ∈ bad) ∪
        (P.filter fun S ↦ flipCand S ∈ bad) := by
      intro S hS; simp only [goodS, Finset.mem_union, Finset.mem_filter]; tauto
    have h1 := Finset.card_le_card hPsub
    have h2 := Finset.card_union_le (goodS ∪ P.filter fun S ↦ cand S ∈ bad)
      (P.filter fun S ↦ flipCand S ∈ bad)
    have h3 := Finset.card_union_le goodS (P.filter fun S ↦ cand S ∈ bad)
    have hPcard : P.card = Nat.choose (n - 2) ((n - 2) / 2) := by
      rw [Finset.card_powersetCard, hIcard]
    omega
  obtain ⟨S, hS⟩ := hne
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  rcases hS with ⟨⟨hSI, hScard⟩, hcand_bad, hflip_bad⟩
  have hmk_mem : ∀ c₀ ci : ℝ, (c₀ = 1 ∨ c₀ = -1) → (ci = 1 ∨ ci = -1) → c₀ + ci = 0 →
      mkV c₀ ci S ∈ middleLayerPmVectors n := by
    intro c₀ ci hc₀ hci hsum0
    refine mem_middleLayerPmVectors_iff.mpr ⟨fun k ↦ ?_, ?_⟩
    · dsimp only [mkV]; split_ifs <;> simp [hc₀, hci]
    · have hsumI : ∑ k ∈ I, mkV c₀ ci S k = 0 := by
        have hc : ∀ k ∈ I, mkV c₀ ci S k = if k ∈ S then (1 : ℝ) else -1 := fun k hk ↦ by
          have hk0 : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [mkV, hk0, hki]
        rw [Finset.sum_congr rfl hc, Finset.sum_ite, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hSI, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
          nsmul_eq_mul, hScard, show (I.filter (fun k ↦ k ∉ S)).card = I.card - S.card by
            have := Finset.card_filter_add_card_filter_not (s := I) (p := fun k ↦ k ∈ S)
            rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSI] at this; omega,
          hIcard, hScard]
        obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
        rw [show (2 * m - 2) / 2 = m - 1 by omega, show 2 * m - 2 - (m - 1) = m - 1 by omega]
        ring
      rw [← Finset.add_sum_erase Finset.univ (mkV c₀ ci S) (Finset.mem_univ ⟨0, by omega⟩),
        ← Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) (mkV c₀ ci S)
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
        Finset.erase_right_comm, hsumI, show mkV c₀ ci S ⟨0, by omega⟩ = c₀ by simp [mkV],
        show mkV c₀ ci S i = ci by simp [mkV, hi], add_zero, hsum0]
  refine ⟨cand S, flipCand S, hmk_mem 1 (-1) (Or.inl rfl) (Or.inr rfl) (by norm_num),
    hmk_mem (-1) 1 (Or.inr rfl) (Or.inl rfl) (by norm_num), ?_, ?_, ?_⟩
  · refine isPmDistinct_iff.mpr ⟨?_, ?_⟩
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simp [cand, flipCand, mkV] at h0; norm_num at h0
    · intro h
      obtain ⟨k, hkI⟩ := Finset.card_pos.mp (by rw [hIcard]; omega : 0 < I.card)
      have hk0 : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hkI).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkI).2).1
      have hk_eq := congrFun h k
      simp [cand, flipCand, mkV, hk0, hki] at hk_eq
      split_ifs at hk_eq <;> norm_num at hk_eq
  · intro a ha
    refine ⟨isPmDistinct_iff.mpr ⟨?_, ?_⟩, isPmDistinct_iff.mpr ⟨?_, ?_⟩⟩
    · exact fun h ↦ hcand_bad (Finset.mem_union_left _ (h ▸ ha))
    · exact fun h ↦ hcand_bad (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, h.symm⟩))
    · exact fun h ↦ hflip_bad (Finset.mem_union_left _ (h ▸ ha))
    · exact fun h ↦ hflip_bad (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, h.symm⟩))
  · ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk0 : k = ⟨0, by omega⟩
    · subst hk0
      simp [cand, flipCand, mkV, Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hi' 1]; ring
    · by_cases hki : k = i
      · subst hki
        simp only [cand, flipCand, mkV, hk0, ↓reduceIte, Pi.single_eq_same, mul_sub, mul_one,
          Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hk0 1]
        ring
      · simp [cand, flipCand, mkV, hk0, hki]

/-- Greedy construction of `R * (n - 1)` pairs `(vp i j, vm i j)` and an extra vector `w` in
`middleLayerPmVectors n`, pairwise `(∼)`-distinct and satisfying `vp i j - vm i j = 2 • (e₀ - eᵢ)`
whenever `4 * R * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2)`. -/
theorem exists_greedy_pm_system {n R : ℕ} (he : Even n) (hn : 2 ≤ n) (_hR : 1 ≤ R)
    (hbound : 4 * R * (n - 1) < Nat.choose (n - 2) ((n - 2) / 2)) :
    ∃ (vp vm : {i : Fin n // i ≠ ⟨0, by omega⟩} → Fin R → (Fin n → ℝ))
      (w : Fin n → ℝ),
      (∀ i j, vp i j ∈ middleLayerPmVectors n ∧ vm i j ∈ middleLayerPmVectors n) ∧
      (∀ i j, vp i j - vm i j =
        (2 : ℝ) • ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single i.1 1) : Fin n → ℝ)) ∧
      (∀ i₁ j₁ i₂ j₂,
        ((i₁, j₁) = (i₂, j₂) → IsPmDistinct (vp i₁ j₁) (vm i₂ j₂)) ∧
        ((i₁, j₁) ≠ (i₂, j₂) →
          IsPmDistinct (vp i₁ j₁) (vp i₂ j₂) ∧ IsPmDistinct (vp i₁ j₁) (vm i₂ j₂) ∧
          IsPmDistinct (vm i₁ j₁) (vm i₂ j₂))) ∧
      w ∈ middleLayerPmVectors n ∧
      (∀ i j, IsPmDistinct w (vp i j) ∧ IsPmDistinct w (vm i j)) := by
  classical
  have hn4 : 4 ≤ n := by
    by_contra hlt
    obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
    have hn2 : 2 * m = 2 := by omega
    rw [hn2] at hbound
    have hch : Nat.choose (2 - 2) ((2 - 2) / 2) = 1 := by decide
    have hmul : 4 * R * (2 - 1) = 4 * R := by omega
    rw [hch, hmul] at hbound; omega
  let ι := {i : Fin n // i ≠ ⟨0, by omega⟩} × Fin R
  have hcard_sub : Fintype.card {i : Fin n // i ≠ ⟨0, by omega⟩} = n - 1 := by
    simp [Fintype.card_fin]
  have hcard_ι : Fintype.card ι = (n - 1) * R := by
    rw [Fintype.card_prod, hcard_sub, Fintype.card_fin]
  have h4bound : 4 * Fintype.card ι < Nat.choose (n - 2) ((n - 2) / 2) := by
    rw [hcard_ι, show 4 * ((n - 1) * R) = 4 * R * (n - 1) by ring]; exact hbound
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hstep : ∀ (m : ℕ) (hm : m ≤ Fintype.card ι),
      ∃ (vp vm : Fin m → (Fin n → ℝ)),
        (∀ t : Fin m,
          let idx := e.symm ⟨t.1, Nat.lt_of_lt_of_le t.isLt hm⟩
          vp t ∈ middleLayerPmVectors n ∧ vm t ∈ middleLayerPmVectors n ∧
          vp t - vm t = (2 : ℝ) •
            ((Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single idx.1.1 1) : Fin n → ℝ)) ∧
        (∀ t₁ t₂ : Fin m,
          (t₁ = t₂ → IsPmDistinct (vp t₁) (vm t₂)) ∧
          (t₁ < t₂ →
            IsPmDistinct (vp t₁) (vp t₂) ∧ IsPmDistinct (vp t₁) (vm t₂) ∧
            IsPmDistinct (vm t₁) (vp t₂) ∧ IsPmDistinct (vm t₁) (vm t₂))) := by
    intro m hm
    induction m with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
    | succ m ih =>
      obtain ⟨vp₀, vm₀, hmem₀, hdist₀⟩ := ih (by omega)
      let A : Finset (Fin n → ℝ) := Finset.univ.image vp₀ ∪ Finset.univ.image vm₀
      have hAcard : A.card ≤ 2 * m :=
        (Finset.card_union_le (Finset.univ.image vp₀) (Finset.univ.image vm₀)).trans (by
          have h2 : (Finset.univ.image vp₀).card ≤ m :=
            Finset.card_image_le.trans_eq (Finset.card_fin m)
          have h3 : (Finset.univ.image vm₀).card ≤ m :=
            Finset.card_image_le.trans_eq (Finset.card_fin m)
          omega)
      have hAbound : 2 * A.card < Nat.choose (n - 2) ((n - 2) / 2) := by omega
      let idx := e.symm ⟨m, by omega⟩
      obtain ⟨vp_new, vm_new, hvpm, hvmm, hpm_dist, hA_dist, hdiff⟩ :=
        exists_pm_pair_avoiding he hn4 idx.1.1 idx.1.2 A hAbound
      let vp : Fin (m + 1) → (Fin n → ℝ) := fun t ↦
        if ht : t.1 < m then vp₀ ⟨t.1, ht⟩ else vp_new
      let vm : Fin (m + 1) → (Fin n → ℝ) := fun t ↦
        if ht : t.1 < m then vm₀ ⟨t.1, ht⟩ else vm_new
      refine ⟨vp, vm, fun t ↦ ?_, fun t₁ t₂ ↦ ⟨?_, ?_⟩⟩
      · by_cases ht : t.1 < m
        · have hvp : vp t = vp₀ ⟨t.1, ht⟩ := dite_eq_iff.mpr (Or.inl ⟨ht, rfl⟩)
          have hvm : vm t = vm₀ ⟨t.1, ht⟩ := dite_eq_iff.mpr (Or.inl ⟨ht, rfl⟩)
          rw [hvp, hvm]
          exact hmem₀ ⟨t.1, ht⟩
        · have htm : t.1 = m := by omega
          have hvp : vp t = vp_new := dite_eq_iff.mpr (Or.inr ⟨ht, rfl⟩)
          have hvm : vm t = vm_new := dite_eq_iff.mpr (Or.inr ⟨ht, rfl⟩)
          rw [hvp, hvm]
          exact ⟨hvpm, hvmm, by simpa [idx, htm] using hdiff⟩
      · rintro rfl; by_cases ht : t₁.1 < m
        · have hvp : vp t₁ = vp₀ ⟨t₁.1, ht⟩ := dite_eq_iff.mpr (Or.inl ⟨ht, rfl⟩)
          have hvm : vm t₁ = vm₀ ⟨t₁.1, ht⟩ := dite_eq_iff.mpr (Or.inl ⟨ht, rfl⟩)
          rw [hvp, hvm]
          exact (hdist₀ ⟨t₁.1, ht⟩ ⟨t₁.1, ht⟩).1 rfl
        · have hvp : vp t₁ = vp_new := dite_eq_iff.mpr (Or.inr ⟨ht, rfl⟩)
          have hvm : vm t₁ = vm_new := dite_eq_iff.mpr (Or.inr ⟨ht, rfl⟩)
          rw [hvp, hvm]
          exact hpm_dist
      · intro hlt; by_cases h₂ : t₂.1 < m
        · have h₁ : t₁.1 < m := lt_trans hlt h₂
          have hvp1 : vp t₁ = vp₀ ⟨t₁.1, h₁⟩ := dite_eq_iff.mpr (Or.inl ⟨h₁, rfl⟩)
          have hvm1 : vm t₁ = vm₀ ⟨t₁.1, h₁⟩ := dite_eq_iff.mpr (Or.inl ⟨h₁, rfl⟩)
          have hvp2 : vp t₂ = vp₀ ⟨t₂.1, h₂⟩ := dite_eq_iff.mpr (Or.inl ⟨h₂, rfl⟩)
          have hvm2 : vm t₂ = vm₀ ⟨t₂.1, h₂⟩ := dite_eq_iff.mpr (Or.inl ⟨h₂, rfl⟩)
          rw [hvp1, hvm1, hvp2, hvm2]
          exact (hdist₀ ⟨t₁.1, h₁⟩ ⟨t₂.1, h₂⟩).2 hlt
        · have h₁ : t₁.1 < m := by omega
          have h1A := hA_dist (vp₀ ⟨t₁.1, h₁⟩)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          have h2A := hA_dist (vm₀ ⟨t₁.1, h₁⟩)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          have hvp1 : vp t₁ = vp₀ ⟨t₁.1, h₁⟩ := dite_eq_iff.mpr (Or.inl ⟨h₁, rfl⟩)
          have hvm1 : vm t₁ = vm₀ ⟨t₁.1, h₁⟩ := dite_eq_iff.mpr (Or.inl ⟨h₁, rfl⟩)
          have hvp2 : vp t₂ = vp_new := dite_eq_iff.mpr (Or.inr ⟨h₂, rfl⟩)
          have hvm2 : vm t₂ = vm_new := dite_eq_iff.mpr (Or.inr ⟨h₂, rfl⟩)
          rw [hvp1, hvm1, hvp2, hvm2]
          exact ⟨h1A.1.symm, h1A.2.symm, h2A.1.symm, h2A.2.symm⟩
  obtain ⟨vpFin, vmFin, hmemFin, hdistFin⟩ := hstep (Fintype.card ι) le_rfl
  let Aall : Finset (Fin n → ℝ) := Finset.univ.image vpFin ∪ Finset.univ.image vmFin
  have hAall_card : Aall.card ≤ 2 * Fintype.card ι :=
    (Finset.card_union_le (Finset.univ.image vpFin) (Finset.univ.image vmFin)).trans (by
      have h2 : (Finset.univ.image vpFin).card ≤ Fintype.card ι :=
        Finset.card_image_le.trans_eq (Finset.card_fin _)
      have h3 : (Finset.univ.image vmFin).card ≤ Fintype.card ι :=
        Finset.card_image_le.trans_eq (Finset.card_fin _)
      omega)
  have hi₀ : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
  obtain ⟨w, _, hw_mem, _, _, hAw, _⟩ :=
    exists_pm_pair_avoiding he hn4 ⟨1, by omega⟩ hi₀ Aall (by omega)
  let vp : {i : Fin n // i ≠ ⟨0, by omega⟩} → Fin R → (Fin n → ℝ) := fun i j ↦ vpFin (e (i, j))
  let vm : {i : Fin n // i ≠ ⟨0, by omega⟩} → Fin R → (Fin n → ℝ) := fun i j ↦ vmFin (e (i, j))
  refine ⟨vp, vm, w, fun i j ↦ ⟨(hmemFin (e (i, j))).1, (hmemFin (e (i, j))).2.1⟩, fun i j ↦ ?_,
    fun i₁ j₁ i₂ j₂ ↦ ⟨fun hij ↦ (hdistFin _ _).1 (congrArg e hij), fun hne ↦ ?_⟩, hw_mem,
    fun i j ↦ ⟨(hAw (vpFin (e (i, j)))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).1,
      (hAw (vmFin (e (i, j)))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).1⟩⟩
  · have hsub := (hmemFin (e (i, j))).2.2
    have he_eq : e.symm ⟨(e (i, j)).1, by omega⟩ = (i, j) := by simp
    simpa [vp, vm, he_eq] using hsub
  · have hene : e (i₁, j₁) ≠ e (i₂, j₂) := fun h ↦ hne (e.injective h)
    rcases lt_or_gt_of_ne hene with hlt | hgt
    · have h := (hdistFin (e (i₁, j₁)) (e (i₂, j₂))).2 hlt; exact ⟨h.1, h.2.1, h.2.2.2⟩
    · have h := (hdistFin (e (i₂, j₂)) (e (i₁, j₁))).2 hgt
      exact ⟨h.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

end Papers.arxiv_2512_03273
