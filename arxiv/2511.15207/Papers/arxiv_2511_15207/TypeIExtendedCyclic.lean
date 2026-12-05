module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15207.TypeICyclicBase

import Mathlib.Tactic.FinCases

/-!
# Extended Cyclic Type-I Regular GRCs

Extended cyclic shift permutation `extendedCyclicPerm` and the SBDH Griesmer lower bound
for Type-I regular GRCs constructed from extended cyclic codes
(`arXiv:2511.15207v1`, Section IV.B, lines 1206–1225).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2511_15207

/-- Extended cyclic shift permutation $\pi' = (1, 2, \ldots, n)(n + 1)$ on `Fin (n + 1)`, acting
as `TauCeti.cyclicShiftPerm n` on `Fin.castSucc` and fixing `Fin.last n`. -/
def extendedCyclicPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (TauCeti.cyclicShiftPerm n i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ ((TauCeti.cyclicShiftPerm n).symm i).castSucc)
  left_inv j := Fin.lastCases (by simp) (fun i ↦ by simp) j
  right_inv j := Fin.lastCases (by simp) (fun i ↦ by simp) j

/-- Definitional expansion of `extendedCyclicPerm`. -/
theorem extendedCyclicPerm_def (n : ℕ) (j : Fin (n + 1)) :
    extendedCyclicPerm n j =
      Fin.lastCases (Fin.last n) (fun i ↦ (TauCeti.cyclicShiftPerm n i).castSucc) j := by rfl

/-- `extendedCyclicPerm` shifts `i.castSucc` via `TauCeti.cyclicShiftPerm n`. -/
@[simp, grind =] theorem extendedCyclicPerm_castSucc (n : ℕ) (i : Fin n) :
    extendedCyclicPerm n i.castSucc = (TauCeti.cyclicShiftPerm n i).castSucc := by
  simp [extendedCyclicPerm]

/-- `extendedCyclicPerm` fixes the parity-check coordinate `Fin.last n`. -/
@[simp, grind =] theorem extendedCyclicPerm_last (n : ℕ) :
    extendedCyclicPerm n (Fin.last n) = Fin.last n := by
  simp [extendedCyclicPerm]

/-- Linear embedding extending an `n`-symbol vector by its negated parity check sum. -/
def extendWordLinearMap (F : Type*) [Ring F] (n : ℕ) :
    (Fin n → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun := extendWord
  map_add' u v := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ by simp) j
    simp [Finset.sum_add_distrib, neg_add_rev, add_comm]
  map_smul' a u := by
    ext j; refine Fin.lastCases (by simp [Finset.mul_sum]) (fun i ↦ by simp) j

/-- Parity extension maps codewords of `C₀` into `extendedCode C₀`. -/
theorem extendWord_mem_extendedCode {F : Type*} [Ring F] {n : ℕ}
    {C₀ : TauCeti.LinearCode F (Fin n)} {c : Fin n → F} (hc : c ∈ C₀) :
    extendWord c ∈ extendedCode C₀ :=
  mem_extendedCode.mpr ⟨by simpa only [extendWord_castSucc] using hc, by simp⟩

/-- Iterated `extendedCyclicPerm` commutes with parity extension `extendWord`. -/
theorem permAct_extendedCyclicPerm_pow_extendWord {F : Type*} [Ring F] {n : ℕ}
    (s : ℕ) (c : Fin n → F) :
    permAct (extendedCyclicPerm n ^ s) (extendWord c) =
      extendWord (permAct (TauCeti.cyclicShiftPerm n ^ s) c) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hstep : ∀ u : Fin n → F, permAct (extendedCyclicPerm n) (extendWord u) =
        extendWord (permAct (TauCeti.cyclicShiftPerm n) u) := fun u ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ by simp) j
      simp [permAct_apply, Equiv.sum_comp (TauCeti.cyclicShiftPerm n) u]
    have hmul : ∀ {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (w : Fin N → F),
        permAct (σ * τ) w = permAct τ (permAct σ w) := fun _ _ _ ↦ rfl
    rw [pow_succ, hmul, ih, hstep, pow_succ, hmul]

/-- Hamming weight of `extendWord c` equals `hammingNorm c` plus parity indicator. -/
theorem hammingNorm_extendWord {F : Type*} [Ring F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) :
    hammingNorm (extendWord c) = hammingNorm c + if ∑ i : Fin n, c i = 0 then 0 else 1 := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_castSucc, extendWord_castSucc,
    extendWord_last, neg_ne_zero]
  by_cases hs : ∑ i : Fin n, c i = 0 <;> simp [hs]

/-- Computational upper bound on extended cyclic Type-I GRC `subBlockMinDist`. -/
theorem subBlockMinDist_extendedCyclic_le_countP {F : Type*} [Field F] [DecidableEq F]
    {m n r : ℕ} [NeZero n] {C₀ : TauCeti.LinearCode F (Fin n)} {c : Fin n → F}
    (hc : c ∈ C₀) (hc0 : c ≠ 0) (supp : ℕ → Bool)
    (hsupp : ∀ i : Fin n, c i ≠ 0 ↔ supp i.1 = true)
    (lastNz : Bool) (hlast : (∑ i : Fin n, c i ≠ 0) ↔ lastNz = true)
    (ts : List ℕ) (hts_lt : ∀ t ∈ ts, t < m) (hts_nd : ts.Nodup) (hts_len : ts.length = r)
    (hr : 0 < r) :
    subBlockMinDist (regularTypeIGRC (extendedCode C₀) (extendedCyclicPerm n) m) r ≤
      (if lastNz then 1 else 0) +
        (List.range n).countP (fun i ↦ ts.any fun t ↦ supp ((i + t) % n)) := by
  let T := listToFinsetFin ts hts_lt
  have hT_card : T.card = r := (listToFinsetFin_card hts_lt hts_nd).trans hts_len
  have hec_ne : extendWord c ≠ 0 := fun h0 ↦ hc0 (funext fun i ↦ by
    simpa using congrFun h0 i.castSucc)
  refine (subBlockMinDist_le_of_mem (extendedCyclicPerm n)
    (extendWord_mem_extendedCode hc) hec_ne hT_card hr).trans_eq ?_
  obtain ⟨t_head, ht_head⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hlast_iff : (∃ t ∈ T, permAct (extendedCyclicPerm n ^ t.1) (extendWord c) (Fin.last n) ≠ 0)
      ↔ lastNz = true := by
    rw [← hlast]; refine ⟨fun ⟨t, _, hne⟩ ↦ ?_, fun hne ↦ ⟨t_head, ht_head, ?_⟩⟩
    · rw [permAct_extendedCyclicPerm_pow_extendWord, extendWord_last, neg_ne_zero] at hne
      rwa [permAct_def, Equiv.sum_comp] at hne
    · rwa [permAct_extendedCyclicPerm_pow_extendWord, extendWord_last, neg_ne_zero, permAct_def,
        Equiv.sum_comp]
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← card_filter_shift_eq_countP supp hsupp ts hts_lt]
  have hrest : (∑ i : Fin n,
      if ∃ t ∈ T, permAct (extendedCyclicPerm n ^ t.1) (extendWord c) i.castSucc ≠ 0 then 1 else 0)
      = (Finset.univ.filter fun i : Fin n ↦
          ∃ t ∈ T, permAct (TauCeti.cyclicShiftPerm n ^ t.1) c i ≠ 0).card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [permAct_extendedCyclicPerm_pow_extendWord, extendWord_castSucc]
  rw [hrest, add_comm]; congr 1
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hlast_iff.mp h1) h2
  · exact absurd (hlast_iff.mpr h2) h1
  · rfl

/-- Lower bound on the sub-block distance hierarchy of a Type-I regular GRC constructed from an
extended cyclic code $\widehat{C}$ under `extendedCyclicPerm n` when
`hammingMinDist (extendedCode C) = d + 1`, `AtMostOneLinearFactor h`, and
`HasIrredFactorDegGeTwo h`: for all `1 ≤ r ≤ m ≤ kappaDeg h`,
`griesmerBound q r (d + 1) ≤ subBlockMinDist (regularTypeIGRC (extendedCode C) π' m) r`. -/
theorem subBlockMinDist_regularTypeIGRC_extendedCyclic_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1)
    (hlin : AtMostOneLinearFactor h) (hirr : HasIrredFactorDegGeTwo h)
    (hd_ext : (extendedCode (TauCeti.cyclicCodeOfGenPoly n g) :
        Set (Fin (n + 1) → F)).hammingMinDist =
      (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist + 1)
    {m r : ℕ} (hm : m ≤ kappaDeg h) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    TauCeti.griesmerBound (Fintype.card F) r
        ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist + 1) ≤
      subBlockMinDist
        (regularTypeIGRC (extendedCode (TauCeti.cyclicCodeOfGenPoly n g))
          (extendedCyclicPerm n) m) r := by
  let C₀ := TauCeti.cyclicCodeOfGenPoly n g
  obtain ⟨hfin, _, hh0⟩ := finrank_cyclicCode_mul hgh
  obtain ⟨p, hp_irr, hph, _, hp_eq⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr
  have hC_ne : C₀ ≠ ⊥ := fun hbot ↦ by
    have h0 : Module.finrank F C₀ = 0 := Submodule.finrank_eq_zero.mpr hbot
    have := natDegree_le_of_dvd hph hh0; dsimp only [C₀] at h0; omega
  have heC_ne : extendedCode C₀ ≠ ⊥ := fun hbot ↦ hC_ne (Submodule.finrank_eq_zero.mp
    ((finrank_extendedCode C₀).symm.trans (Submodule.finrank_eq_zero.mpr hbot)))
  have hcyc : TauCeti.IsCyclicCode C₀ := TauCeti.isCyclicCode_cyclicCodeOfGenPoly ⟨h, hgh.symm⟩
  rw [le_subBlockMinDist_iff hrm]; intro T hT
  have hT_pos : 0 < T.card := by omega
  rw [le_blockMinDist_iff_blockWeight
    (subBlockCodeFinset_ne_bot heC_ne (extendedCyclicPerm n) hT_pos)]
  intro y hy hy0
  rw [mem_subBlockCodeFinset] at hy; obtain ⟨w, hw, hwy⟩ := hy
  rw [mem_regularTypeIGRC] at hw; obtain ⟨v, hv, hwv⟩ := hw
  let c : Fin n → F := fun i ↦ v i.castSucc
  have hc : c ∈ C₀ := (mem_extendedCode.mp hv).1
  have hv_eq : v = extendWord c := by
    ext j; exact Fin.lastCases ((mem_extendedCode.mp hv).2.trans (extendWord_last c).symm)
      (fun i ↦ by simp [c]) j
  have hy_eq : ∀ (s : Fin T.card) (j : Fin (n + 1)),
      y (finProdFinEquiv (s, j)) =
        extendWord ((cyclicShiftAct^[(T.orderEmbOfFin rfl s).1]) c) j := fun s j ↦ by
    rw [← hwy s j, congrFun (hwv (T.orderEmbOfFin rfl s)) j, hv_eq,
      permAct_extendedCyclicPerm_pow_extendWord, permAct_cyclicShiftPerm_pow_eq_iterate]
  have hc0 : c ≠ 0 := fun hcz ↦ hy0 (by
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
      hy_eq, hcz, ← permAct_cyclicShiftPerm_pow_eq_iterate]
    have h0p : permAct (TauCeti.cyclicShiftPerm n ^ (T.orderEmbOfFin rfl s).1) (0 : Fin n → F) =
        0 := rfl
    rw [h0p]; exact Fin.lastCases (by simp) (fun i ↦ by simp) j)
  rcases lt_or_eq_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n) :
      hammingNorm c ≤ n) with hcw_lt | hcw_eq
  · have hli_c := (linearIndependent_cyclicShifts_of_mem_cyclicCode hgh hlin hirr hc hc0 hcw_lt
      hm).comp (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl).injective
    have hinj_ext : LinearMap.ker (extendWordLinearMap F n) = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun u₁ u₂ hu ↦ funext fun i ↦ by
        simpa [extendWordLinearMap] using congrFun hu i.castSucc
    let rows : Fin T.card → Fin (n + 1) → F := fun s ↦
      extendWordLinearMap F n ((cyclicShiftAct^[(T.orderEmbOfFin rfl s).1]) c)
    have hgb := griesmerBound_le_card_supportUnion_finset (extendedCode C₀) rows
      (fun _ ↦ extendWord_mem_extendedCode (cyclicShiftAct_iterate_mem hcyc _ hc))
      (hli_c.map' (extendWordLinearMap F n) hinj_ext)
    rw [← hT, ← hd_ext]; refine hgb.trans_eq ?_; rw [blockWeight_def]; congr 1; ext j
    rw [Finset.mem_filter, Finset.mem_filter]; simp [rows, extendWordLinearMap, hy_eq]
  · have hall_ne : ∀ i : Fin n, c i ≠ 0 := fun i ↦ (Finset.card_filter_eq_iff.mp
      (by simpa [hammingNorm] using hcw_eq)) i (Finset.mem_univ i)
    have hn_le_bw : n ≤ blockWeight T.card (n + 1) y := by
      rw [blockWeight_def]
      have hsub : (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb ⊆
          Finset.univ.filter (fun j : Fin (n + 1) ↦
            ∃ s : Fin T.card, y (finProdFinEquiv (s, j)) ≠ 0) := fun j hj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hT_pos⟩, ?_⟩
        change y (finProdFinEquiv (⟨0, hT_pos⟩, i.castSucc)) ≠ 0
        rw [hy_eq, extendWord_castSucc, ← permAct_cyclicShiftPerm_pow_eq_iterate, permAct_apply]
        exact hall_ne _
      simpa using Finset.card_le_card hsub
    have hndvd_g : ¬ ((X - C (1 : F)) ∣ g) := fun hXg ↦ by
      have hall_sum : ∀ z ∈ C₀, ∑ i : Fin n, z i = 0 := fun z hz ↦ by
        simpa [TauCeti.eval_codewordToPoly] using
          dvd_iff_isRoot.mp (dvd_trans hXg (TauCeti.mem_cyclicCodeOfGenPoly.mp hz))
      obtain ⟨w₀, hw₀, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
      have hd_ge : (C₀ : Set (Fin n → F)).hammingMinDist + 1 ≤
          (C₀ : Set (Fin n → F)).hammingMinDist := by
        rw [Set.le_hammingMinDist_iff ⟨0, C₀.zero_mem, w₀, hw₀, hw₀0.symm⟩]
        intro x₁ hx₁ x₂ hx₂ hne
        have he_ne : extendWord x₁ ≠ extendWord x₂ := fun heq ↦ hne (funext fun i ↦ by
          simpa using congrFun heq i.castSucc)
        have hle := Set.hammingMinDist_le (C := (extendedCode C₀ : Set (Fin (n + 1) → F)))
          (extendWord_mem_extendedCode hx₁) (extendWord_mem_extendedCode hx₂) he_ne
        have hdist_eq : hammingDist (extendWord x₁) (extendWord x₂) = hammingDist x₁ x₂ := by
          have hsub_eq : extendWord x₁ - extendWord x₂ = extendWord (x₁ - x₂) :=
            (map_sub (extendWordLinearMap F n) x₁ x₂).symm
          rw [show hammingDist (extendWord x₁) (extendWord x₂) =
            hammingNorm (extendWord (x₁ - x₂)) by
              rw [← hsub_eq]; simp [hammingDist, hammingNorm, sub_ne_zero],
            show hammingDist x₁ x₂ = hammingNorm (x₁ - x₂) by
              simp [hammingDist, hammingNorm, sub_ne_zero],
            hammingNorm_extendWord, hall_sum _ (C₀.sub_mem hx₁ hx₂)]; simp
        dsimp only [C₀] at hle ⊢; rw [← hd_ext]; exact hle.trans_eq hdist_eq
      omega
    have hX_dvd_prod : X - C (1 : F) ∣ g * h := by rw [hgh, dvd_iff_isRoot, IsRoot]; simp
    have hX_dvd_h : X - C (1 : F) ∣ h :=
      ((irreducible_X_sub_C (1 : F)).prime.dvd_or_dvd hX_dvd_prod).resolve_left hndvd_g
    have hX_ndvd_p : ¬ (X - C (1 : F) ∣ p) := fun hd ↦ by
      rcases hp_irr.dvd_iff.mp hd with hu | hassoc
      · exact (irreducible_X_sub_C (1 : F)).not_isUnit hu
      · have := natDegree_le_of_dvd hassoc.dvd (monic_X_sub_C (1 : F)).ne_zero
        rw [natDegree_X_sub_C] at this; omega
    have hr1_le : r + 1 ≤ h.natDegree := by
      have hdeg_le := natDegree_le_of_dvd
        (((irreducible_X_sub_C (1 : F)).coprime_iff_not_dvd.mpr hX_ndvd_p).mul_dvd hX_dvd_h hph) hh0
      rw [natDegree_mul (monic_X_sub_C (1 : F)).ne_zero hp_irr.ne_zero, natDegree_X_sub_C,
        hp_eq] at hdeg_le; omega
    have hgb_eC := TauCeti.griesmerBound_le_card heC_ne
    dsimp only [C₀] at hgb_eC
    rw [Fintype.card_fin, finrank_extendedCode, hfin, hd_ext] at hgb_eC
    have hgb_r1 := (TauCeti.griesmerBound_mono_middle hr1_le _ _).trans hgb_eC
    rw [TauCeti.griesmerBound_def, Finset.sum_range_succ, ← TauCeti.griesmerBound_def] at hgb_r1
    have hterm_pos : 1 ≤ ((TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist + 1 +
        Fintype.card F ^ r - 1) / Fintype.card F ^ r :=
      Nat.div_pos (by omega) (pow_pos Fintype.card_pos r)
    omega


end Papers.arxiv_2511_15207
