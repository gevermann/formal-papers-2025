module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "On the convergence of computational methods for the online bin stretching problem",
   arXiv:2506.17271, https://arxiv.org/abs/2506.17271. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17271.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Repacking Lemma for Incremented Integer Item Lists

This module proves the repacking lemma (Lemma 2.2) of Lhomme, Catusse, and Brauner
(arXiv:2506.17271) together with its corollaries for the scaled granularity `scaledGranularity`
and integer bin capacities, using only standard Lean axioms.
-/

namespace Papers.arxiv_2506_17271

public section

noncomputable section

/-! ### Private bin-repacking helpers -/

private def binFiber {m : ℕ} {I : List ℕ} (assign : Fin I.length → Fin m) (b : Fin m) :
    Finset (Fin I.length) :=
  Finset.univ.filter (fun i => assign i = b)

private def binOrigLoad {m : ℕ} (I : List ℕ) (assign : Fin I.length → Fin m) (b : Fin m) : ℕ :=
  ∑ i ∈ binFiber assign b, I[i]

private def binLoad {m : ℕ} (I : List ℕ) (assign : Fin I.length → Fin m) (b : Fin m) : ℕ :=
  ∑ i ∈ binFiber assign b, (I[i] + 1)

private def isCritical {m : ℕ} (h : ℕ) (I : List ℕ) (assign : Fin I.length → Fin m)
    (b : Fin m) : Prop :=
  (h : ℝ) + Real.sqrt h < (binLoad I assign b : ℝ)

private def critItems {m : ℕ} (h : ℕ) (I : List ℕ) (assign : Fin I.length → Fin m) : ℕ :=
  ∑ b : Fin m, @ite ℕ (isCritical h I assign b) (Classical.propDecidable _)
    (binFiber assign b).card 0

private lemma list_sum_eq_fin_sum_nat (I : List ℕ) :
    I.sum = ∑ i : Fin I.length, I[i] := by
  induction I with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) => (a :: l)[i])).symm

private lemma binLoad_eq {m : ℕ} (I : List ℕ) (assign : Fin I.length → Fin m) (b : Fin m) :
    binLoad I assign b = binOrigLoad I assign b + (binFiber assign b).card := by
  simp [binLoad, binOrigLoad, Finset.sum_add_distrib]

private lemma sum_binLoad_eq {m : ℕ} (I : List ℕ) (assign : Fin I.length → Fin m) :
    ∑ b : Fin m, binLoad I assign b = I.length + I.sum := by
  have hpart :
      ∑ b : Fin m, binLoad I assign b = ∑ i : Fin I.length, (I[i] + 1) := by
    simp only [binLoad, binFiber]
    exact Finset.sum_fiberwise_of_maps_to (g := assign) (fun _ _ => Finset.mem_univ _) _
  rw [hpart, Finset.sum_add_distrib, ← list_sum_eq_fin_sum_nat]
  simp [Nat.add_comm]

private lemma exists_safe_bin {m h : ℕ} (hm : 0 < m) (I : List ℕ)
    (assign : Fin I.length → Fin m) (hsum : I.length + I.sum < m * h) :
    ∃ s : Fin m, binLoad I assign s < h := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (binLoad I assign) hne with ⟨s, _, hs⟩
  refine ⟨s, ?_⟩
  have hmul : m * binLoad I assign s < m * h := by
    calc m * binLoad I assign s
        = ∑ _b : Fin m, binLoad I assign s := by simp
      _ ≤ ∑ b : Fin m, binLoad I assign b :=
        Finset.sum_le_sum fun b _ => hs b (Finset.mem_univ b)
      _ = I.length + I.sum := sum_binLoad_eq I assign
      _ < m * h := hsum
  exact lt_of_mul_lt_mul_left hmul (Nat.zero_le m)

private lemma exists_small_item_of_critical {m h : ℕ} (hh : 0 < h) (I : List ℕ)
    (assign : Fin I.length → Fin m) {b : Fin m}
    (hcrit : isCritical h I assign b) (horig : binOrigLoad I assign b ≤ h) :
    ∃ i₀ ∈ binFiber assign b, (I[i₀] : ℝ) < Real.sqrt h := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hsq_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hhR
  have hload : (binLoad I assign b : ℝ) =
      (binOrigLoad I assign b : ℝ) + ((binFiber assign b).card : ℝ) := by
    exact_mod_cast binLoad_eq I assign b
  have horigR : (binOrigLoad I assign b : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr horig
  have hcard_gt : Real.sqrt h < ((binFiber assign b).card : ℝ) := by
    have hc : (h : ℝ) + Real.sqrt h < (binLoad I assign b : ℝ) := hcrit
    linarith
  have hcard_pos : 0 < (binFiber assign b).card := by
    have : (0 : ℝ) < ((binFiber assign b).card : ℝ) := hsq_pos.trans hcard_gt
    exact_mod_cast this
  have hne : (binFiber assign b).Nonempty := Finset.card_pos.mp hcard_pos
  rcases Finset.exists_min_image (binFiber assign b) (fun i => I[i]) hne with ⟨i₀, hi₀, hmin⟩
  refine ⟨i₀, hi₀, ?_⟩
  have hmul_nat : (binFiber assign b).card * I[i₀] ≤ h := by
    calc (binFiber assign b).card * I[i₀]
        = ∑ _i ∈ binFiber assign b, I[i₀] := by simp
      _ ≤ ∑ i ∈ binFiber assign b, I[i] := Finset.sum_le_sum fun i hi => hmin i hi
      _ = binOrigLoad I assign b := rfl
      _ ≤ h := horig
  have hmulR : ((binFiber assign b).card : ℝ) * (I[i₀] : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hmul_nat
  have hsq_mul : Real.sqrt h * Real.sqrt h = (h : ℝ) := Real.mul_self_sqrt hhR.le
  by_contra hge
  have hle : Real.sqrt h ≤ (I[i₀] : ℝ) := not_lt.mp hge
  nlinarith

private lemma binFiber_update_target {m : ℕ} {I : List ℕ} (assign : Fin I.length → Fin m)
    {i₀ : Fin I.length} {s : Fin m} :
    binFiber (Function.update assign i₀ s) s = insert i₀ (binFiber assign s) := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp [binFiber]
  · simp [binFiber, hi]

private lemma binFiber_update_source {m : ℕ} {I : List ℕ} (assign : Fin I.length → Fin m)
    {i₀ : Fin I.length} {b s : Fin m} (hbs : b ≠ s) :
    binFiber (Function.update assign i₀ s) b = (binFiber assign b).erase i₀ := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp [binFiber, hbs.symm]
  · simp [binFiber, hi]

private lemma binFiber_update_other {m : ℕ} {I : List ℕ} (assign : Fin I.length → Fin m)
    {i₀ : Fin I.length} {b s c : Fin m} (hassign : assign i₀ = b)
    (hcb : c ≠ b) (hcs : c ≠ s) :
    binFiber (Function.update assign i₀ s) c = binFiber assign c := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp [binFiber, hassign, hcb.symm, hcs.symm]
  · simp [binFiber, Function.update_of_ne hi]

private lemma exists_noncritical_assign {m h : ℕ} (hm : 0 < m) (hh : 0 < h) (I : List ℕ)
    (hsum : I.length + I.sum < m * h) :
    ∀ k : ℕ, ∀ assign : Fin I.length → Fin m,
      critItems h I assign = k →
      (∀ b : Fin m, isCritical h I assign b → binOrigLoad I assign b ≤ h) →
      ∃ assign' : Fin I.length → Fin m,
        ∀ b : Fin m, (binLoad I assign' b : ℝ) ≤ (h : ℝ) + Real.sqrt h := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro assign hk hinv
    by_cases hcrit : ∃ b : Fin m, isCritical h I assign b
    · rcases hcrit with ⟨b, hb⟩
      have horig_b : binOrigLoad I assign b ≤ h := hinv b hb
      rcases exists_small_item_of_critical hh I assign hb horig_b with ⟨i₀, hi₀, hi₀_lt⟩
      have hassign_i₀ : assign i₀ = b := (Finset.mem_filter.mp hi₀).2
      rcases exists_safe_bin hm I assign hsum with ⟨s, hs⟩
      have hbs : b ≠ s := by
        intro heq
        subst heq
        have hsR : (binLoad I assign b : ℝ) < (h : ℝ) := Nat.cast_lt.mpr hs
        have hsq : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
        have hcb : (h : ℝ) + Real.sqrt h < (binLoad I assign b : ℝ) := hb
        linarith
      let assign' : Fin I.length → Fin m := Function.update assign i₀ s
      have hnot_mem_s : i₀ ∉ binFiber assign s := by
        intro hmem
        have : assign i₀ = s := (Finset.mem_filter.mp hmem).2
        exact hbs (hassign_i₀.symm.trans this)
      have hload_s : binLoad I assign' s = binLoad I assign s + (I[i₀] + 1) := by
        simp only [binLoad, assign', binFiber_update_target]
        rw [Finset.sum_insert hnot_mem_s, Nat.add_comm]
      have hnot_crit_s : ¬ isCritical h I assign' s := by
        intro hcs
        have hs_le : (binLoad I assign s : ℝ) + 1 ≤ (h : ℝ) := by
          exact_mod_cast hs
        have hload_sR :
            (binLoad I assign' s : ℝ) = (binLoad I assign s : ℝ) + (I[i₀] : ℝ) + 1 := by
          have hcast : (binLoad I assign' s : ℝ) =
              ((binLoad I assign s + (I[i₀] + 1) : ℕ) : ℝ) := by
            rw [hload_s]
          push_cast at hcast
          linarith
        have hcs' : (h : ℝ) + Real.sqrt h < (binLoad I assign' s : ℝ) := hcs
        linarith
      have horig_b' : binOrigLoad I assign' b ≤ h := by
        have hsub : binFiber assign' b ⊆ binFiber assign b := by
          rw [binFiber_update_source assign hbs]
          exact Finset.erase_subset i₀ _
        calc binOrigLoad I assign' b
            ≤ binOrigLoad I assign b :=
              Finset.sum_le_sum_of_subset hsub
          _ ≤ h := horig_b
      have hinv' : ∀ c : Fin m, isCritical h I assign' c → binOrigLoad I assign' c ≤ h := by
        intro c hc
        by_cases hcs : c = s
        · subst hcs; exact absurd hc hnot_crit_s
        · by_cases hcb : c = b
          · subst hcb; exact horig_b'
          · have hfib : binFiber assign' c = binFiber assign c :=
              binFiber_update_other assign hassign_i₀ hcb hcs
            have hc_old : isCritical h I assign c := by
              simpa [isCritical, binLoad, hfib] using hc
            have horig_eq : binOrigLoad I assign' c = binOrigLoad I assign c := by
              simp [binOrigLoad, hfib]
            rw [horig_eq]
            exact hinv c hc_old
      have hdec : critItems h I assign' < critItems h I assign := by
        simp only [critItems]
        refine Finset.sum_lt_sum ?_ ⟨b, Finset.mem_univ b, ?_⟩
        · intro c _
          by_cases hcs : c = s
          · subst hcs
            simp [hnot_crit_s]
          · by_cases hcb : c = b
            · subst c
              have hcard_lt : (binFiber assign' b).card < (binFiber assign b).card := by
                rw [binFiber_update_source assign hbs]
                exact Finset.card_erase_lt_of_mem hi₀
              split_ifs <;> omega
            · have hfib : binFiber assign' c = binFiber assign c :=
                binFiber_update_other assign hassign_i₀ hcb hcs
              have hcr : isCritical h I assign' c ↔ isCritical h I assign c := by
                simp [isCritical, binLoad, hfib]
              by_cases hcc : isCritical h I assign c
              · simp [hfib, hcc, hcr.mpr hcc]
              · simp [hcc, mt hcr.mp hcc]
        · have hcard_lt : (binFiber assign' b).card < (binFiber assign b).card := by
            rw [binFiber_update_source assign hbs]
            exact Finset.card_erase_lt_of_mem hi₀
          have hcard_pos : 0 < (binFiber assign b).card :=
            Finset.card_pos.mpr ⟨i₀, hi₀⟩
          simp only [hb, ↓reduceIte]
          split_ifs
          · exact hcard_lt
          · exact hcard_pos
      exact ih (critItems h I assign') (hk ▸ hdec) assign' rfl hinv'
    · refine ⟨assign, fun b => ?_⟩
      exact not_lt.mp fun hlt => hcrit ⟨b, hlt⟩

/-! ### Main repacking theorems -/

/-- If a list `I` of natural numbers fits into `m` bins of capacity `h` and satisfies
`I.length + I.sum < m * h`, then incrementing every item by `1` yields a list fitting into `m`
bins of real capacity `h + √h`. -/
theorem repacking_lemma {m h : ℕ} (hm : 0 < m) (hh : 0 < h) (I : List ℕ)
    (hfit : FitsInBins m h I)
    (hsum : I.length + I.sum < m * h) :
    FitsInBins m ((h : ℝ) + Real.sqrt h) (I.map (fun y : ℕ => (y : ℝ) + 1)) := by
  rcases (fitsInBins_def m h I).mp hfit with ⟨assign₀, hassign₀⟩
  have hinv₀ : ∀ b : Fin m, isCritical h I assign₀ b → binOrigLoad I assign₀ b ≤ h :=
    fun b _ => hassign₀ b
  rcases exists_noncritical_assign hm hh I hsum (critItems h I assign₀) assign₀ rfl hinv₀ with
    ⟨assign', hassign'⟩
  rw [fitsInBins_def]
  let e : Fin (I.map (fun y : ℕ => (y : ℝ) + 1)).length ≃ Fin I.length :=
    finCongr (List.length_map _)
  refine ⟨fun i => assign' (e i), fun b => ?_⟩
  have hsum_eq :
      ∑ i ∈ Finset.univ.filter (fun i => assign' (e i) = b),
          (I.map (fun y : ℕ => (y : ℝ) + 1))[i] =
        (binLoad I assign' b : ℝ) := by
    rw [binLoad, Nat.cast_sum]
    refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
    · intro i hi; simpa [binFiber] using hi
    · intro i₁ _ i₂ _ hij; exact e.injective hij
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simpa [binFiber] using hj
    · intro i _
      simp [e]
  rw [hsum_eq]
  exact hassign' b

/-- Applying the repacking lemma at `h = g + ⌊m √g⌋ + 1` bounds the incremented item list by the
scaled granularity `scaledGranularity m g`. -/
theorem repacking_to_scaledGranularity {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (I : List ℕ)
    (hfit : FitsInBins m (g - 1) I)
    (hsum : I.length + I.sum < m * (g + ⌊(m : ℝ) * Real.sqrt g⌋₊ + 1)) :
    FitsInBins m (scaledGranularity m g) (I.map (fun y : ℕ => (y : ℝ) + 1)) := by
  let h : ℕ := g + ⌊(m : ℝ) * Real.sqrt g⌋₊ + 1
  have hh : 0 < h := by omega
  have hfit_h : FitsInBins m h I := hfit.mono_cap (by omega)
  have hpack : FitsInBins m ((h : ℝ) + Real.sqrt h) (I.map (fun y : ℕ => (y : ℝ) + 1)) :=
    repacking_lemma hm hh I hfit_h hsum
  have hh_le_base : (h : ℝ) ≤ scaledBase m g := by
    rw [scaledBase_eq hg]
    have hfl : (⌊(m : ℝ) * Real.sqrt g⌋₊ : ℝ) ≤ (m : ℝ) * Real.sqrt g :=
      Nat.floor_le (by positivity)
    have hcast : (h : ℝ) = (g : ℝ) + (⌊(m : ℝ) * Real.sqrt g⌋₊ : ℝ) + 1 := by
      simp [h]
    linarith
  have hcap_le : (h : ℝ) + Real.sqrt h ≤ scaledGranularity m g := by
    rw [scaledGranularity_def]
    exact add_le_add hh_le_base (Real.sqrt_le_sqrt hh_le_base)
  exact hpack.mono_cap hcap_le

/-- Integer-capacity version of the repacking corollary: whenever `scaledGranularity m g ≤ G`,
the incremented natural-number list `I.map (· + 1)` fits into `m` bins of integer capacity `G`. -/
theorem repacking_to_nat_bins {m g G : ℕ} (hm : 0 < m) (hg : 0 < g)
    (hG : scaledGranularity m g ≤ (G : ℝ)) (I : List ℕ)
    (hfit : FitsInBins m (g - 1) I)
    (hsum : I.length + I.sum < m * (g + ⌊(m : ℝ) * Real.sqrt g⌋₊ + 1)) :
    FitsInBins m G (I.map (· + 1)) := by
  have hreal : FitsInBins m (G : ℝ) (I.map (fun y : ℕ => (y : ℝ) + 1)) :=
    (repacking_to_scaledGranularity hm hg I hfit hsum).mono_cap hG
  rcases (fitsInBins_def m (G : ℝ) _).mp hreal with ⟨assign, hassign⟩
  rw [fitsInBins_def]
  let e : Fin (I.map (· + 1)).length ≃ Fin (I.map (fun y : ℕ => (y : ℝ) + 1)).length :=
    finCongr (by simp)
  refine ⟨fun i => assign (e i), fun b => ?_⟩
  have hsum_eq :
      ((∑ i ∈ Finset.univ.filter (fun i => assign (e i) = b), (I.map (· + 1))[i] : ℕ) : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j => assign j = b),
          (I.map (fun y : ℕ => (y : ℝ) + 1))[j] := by
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i₁ _ i₂ _ hij; exact e.injective hij
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simpa using hj
    · intro i _
      simp [e]
  have hle :
      ((∑ i ∈ Finset.univ.filter (fun i => assign (e i) = b), (I.map (· + 1))[i] : ℕ) : ℝ) ≤
        (G : ℝ) :=
    hsum_eq.trans_le (hassign b)
  exact_mod_cast hle

end

end

end Papers.arxiv_2506_17271
