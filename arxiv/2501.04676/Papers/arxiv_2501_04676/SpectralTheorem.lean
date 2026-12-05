module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04676.Spectrum

/-!
# Spectral Theorems for Nonuniform and Uniform $\mu$-Dichotomy

Formalizes the finite closed-interval Spectral Theorems of Section 3 of `arXiv:2501.04676v1`
(`Theorem 3.11`):

- Extended-real closed intervals `closedERealInterval a b = [a, b] ∩ ℝ` with endpoints
  `a, b ∈ ℝ ∪ {-∞, +∞}` (`EReal`).
- Order-topological classification of open `OrdConnected` rank strata in `ℝ` and finite
  interval-complement decomposition into at most $d$ nonempty closed extended-real intervals with
  $a_i \le b_i < a_{i+1}$.
- The full **Spectral Theorem for Nonuniform $\mu$-Dichotomy (`spectral_theorem_nmuD`)** and
  **Spectral Theorem for Uniform $\mu$-Dichotomy (`spectral_theorem_muD`)**, including projector
  uniqueness, spectral-gap characterization, strict filtration of stable and unstable manifolds
  across distinct spectral gaps, and finiteness/nonemptiness of interval endpoints under
  $(\mathrm{N}\mu, \varepsilon)$-growth (resp. $\mu$-growth).

## Main declarations

- `Papers.arxiv_2501_04676.closedERealInterval`
- `Papers.arxiv_2501_04676.eq_zero_or_eq_one_of_idem_rank`
- `Papers.arxiv_2501_04676.spectral_theorem_nmuD`
- `Papers.arxiv_2501_04676.spectral_theorem_muD`

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Section 3, Theorem 3.11 and its uniform $\mu\mathrm{D}$ counterpart.
-/

public section

namespace Papers.arxiv_2501_04676

open scoped Matrix.Norms.L2Operator

private lemma toEuclideanLin_mul_apply_st {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp]

private lemma toEuclideanLin_one_apply_st {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

/-! ### Extended-real closed intervals and Spectral Theorems -/

/-- Closed interval `[a, b] ∩ ℝ = {x ∈ ℝ : a ≤ x ≤ b}` with endpoints `a, b : EReal` in
`ℝ ∪ {-∞, +∞}`. -/
def closedERealInterval (a b : EReal) : Set ℝ :=
  {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b}

@[simp, grind =]
lemma mem_closedERealInterval_iff {a b : EReal} {x : ℝ} :
    x ∈ closedERealInterval a b ↔ a ≤ (x : EReal) ∧ (x : EReal) ≤ b := by rfl

@[simp]
lemma closedERealInterval_coe_coe (u v : ℝ) :
    closedERealInterval (u : EReal) (v : EReal) = Set.Icc u v := by
  ext x
  simp

private lemma open_ordConnected_eq_Ioo_ereal {U : Set ℝ} (hOpen : IsOpen U)
    (hOrd : U.OrdConnected) (hne : U.Nonempty) :
    let p : EReal := sInf ((fun x : ℝ ↦ (x : EReal)) '' U)
    let q : EReal := sSup ((fun x : ℝ ↦ (x : EReal)) '' U)
    p < q ∧ U = {x : ℝ | p < (x : EReal) ∧ (x : EReal) < q} := by
  intro p q
  have hmem_iff : ∀ x : ℝ, x ∈ U ↔ p < (x : EReal) ∧ (x : EReal) < q := by
    intro x
    constructor
    · intro hx
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hOpen x hx
      have hlo : x - r / 2 ∈ U := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |x - r / 2 - x| = r / 2 := by
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
        linarith)
      have hhi : x + r / 2 ∈ U := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |x + r / 2 - x| = r / 2 := by
          rw [add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith)
      have hp_le : p ≤ ((x - r / 2 : ℝ) : EReal) := sInf_le ⟨x - r / 2, hlo, rfl⟩
      have hq_ge : ((x + r / 2 : ℝ) : EReal) ≤ q := le_sSup ⟨x + r / 2, hhi, rfl⟩
      exact ⟨lt_of_le_of_lt hp_le (EReal.coe_lt_coe_iff.mpr (by linarith)),
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hq_ge⟩
    · rintro ⟨hp_lt, hq_gt⟩
      have hex_lo : ∃ u ∈ U, u < x := by
        by_contra! hall
        refine not_le_of_gt hp_lt (le_sInf ?_)
        rintro _ ⟨u, hu, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hall u hu)
      have hex_hi : ∃ v ∈ U, x < v := by
        by_contra! hall
        refine not_le_of_gt hq_gt (sSup_le ?_)
        rintro _ ⟨v, hv, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hall v hv)
      obtain ⟨u, hu, hux⟩ := hex_lo
      obtain ⟨v, hv, hxv⟩ := hex_hi
      exact hOrd.out hu hv ⟨hux.le, hxv.le⟩
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨h1, h2⟩ := (hmem_iff x₀).mp hx₀
  exact ⟨lt_trans h1 h2, Set.ext hmem_iff⟩

/-- General finite closed-interval decomposition for the complement of at most `d + 1` open,
strictly ordered `OrdConnected` rank strata `G 0, ..., G d` with `G 0` downward-closed and
`G d` upward-closed. -/
private lemma compl_union_open_ordConnected_eq_closedERealIntervals {d : ℕ} [NeZero d]
    (G : Fin (d + 1) → Set ℝ)
    (hOpen : ∀ r, IsOpen (G r))
    (hOrd : ∀ r, (G r).OrdConnected)
    (hStrict : ∀ r₁ r₂, r₁ < r₂ → ∀ x ∈ G r₁, ∀ y ∈ G r₂, x < y)
    (hLow : IsLowerSet (G 0))
    (hUp : IsUpperSet (G (Fin.last d))) :
    ∃ (m : ℕ) (_ : m ≤ d) (a b : Fin m → EReal),
      (∀ i : Fin m, a i ≤ b i) ∧
      (∀ i : Fin m, (closedERealInterval (a i) (b i)).Nonempty) ∧
      (∀ i j : Fin m, i < j → b i < a j) ∧
      (⋃ r : Fin (d + 1), G r)ᶜ = ⋃ i : Fin m, closedERealInterval (a i) (b i) := by
  classical
  let R : List (Fin (d + 1)) := (List.finRange (d + 1)).filter fun r ↦ (G r).Nonempty
  have hR_mem : ∀ r : Fin (d + 1), r ∈ R ↔ (G r).Nonempty := by
    intro r
    simp [R]
  have hR_pair : R.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange (d + 1)).filter _
  let p : Fin (d + 1) → EReal := fun r ↦ sInf ((fun x : ℝ ↦ (x : EReal)) '' G r)
  let q : Fin (d + 1) → EReal := fun r ↦ sSup ((fun x : ℝ ↦ (x : EReal)) '' G r)
  have hpq_char : ∀ r : Fin (d + 1), (G r).Nonempty →
      p r < q r ∧ G r = {x : ℝ | p r < (x : EReal) ∧ (x : EReal) < q r} :=
    fun r hne ↦ open_ordConnected_eq_Ioo_ereal (hOpen r) (hOrd r) hne
  have hp0 : (G 0).Nonempty → p 0 = ⊥ := by
    rintro ⟨x₀, hx₀⟩
    rw [eq_bot_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    induction z using EReal.rec with
    | bot => exact False.elim (not_lt_bot hz)
    | top => exact le_top
    | coe w =>
        have hmem : min w x₀ ∈ G 0 := hLow (min_le_right w x₀) hx₀
        exact le_trans (sInf_le ⟨min w x₀, hmem, rfl⟩)
          (EReal.coe_le_coe_iff.mpr (min_le_left w x₀))
  have hqd : (G (Fin.last d)).Nonempty → q (Fin.last d) = ⊤ := by
    rintro ⟨x₀, hx₀⟩
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
    induction z using EReal.rec with
    | bot => exact bot_le
    | top => exact False.elim (not_top_lt hz)
    | coe w =>
        have hmem : max w x₀ ∈ G (Fin.last d) := hUp (le_max_right w x₀) hx₀
        exact le_trans (EReal.coe_le_coe_iff.mpr (le_max_left w x₀))
          (le_sSup ⟨max w x₀, hmem, rfl⟩)
  have hqp_le : ∀ r₁ r₂ : Fin (d + 1), r₁ < r₂ → (G r₁).Nonempty → (G r₂).Nonempty →
      q r₁ ≤ p r₂ := by
    intro r₁ r₂ hlt _ _
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hStrict r₁ r₂ hlt x hx y hy).le
  by_cases hR_nil : R = []
  · have hunion_empty : (⋃ r : Fin (d + 1), G r) = ∅ := by
      rw [Set.iUnion_eq_empty]
      intro r
      by_contra hne
      have hr : r ∈ R := (hR_mem r).mpr (Set.nonempty_iff_ne_empty.mpr hne)
      rw [hR_nil] at hr
      exact List.not_mem_nil hr
    refine ⟨1, NeZero.one_le, fun _ ↦ ⊥, fun _ ↦ ⊤, fun _ ↦ bot_le,
      fun _ ↦ ⟨0, bot_le, le_top⟩, fun i j hij ↦ by omega, ?_⟩
    rw [hunion_empty, Set.compl_empty]
    ext x
    simp
  · let k : ℕ := R.length
    have hk_pos : 0 < k := List.length_pos_of_ne_nil hR_nil
    let rIdx : Fin k → Fin (d + 1) := fun j ↦ R.get j
    have hrIdx_mono : StrictMono rIdx := fun i j hij ↦ List.pairwise_iff_get.mp hR_pair i j hij
    have hrIdx_ne : ∀ j : Fin k, (G (rIdx j)).Nonempty := fun j ↦
      (hR_mem (rIdx j)).mp (List.get_mem R j)
    let leftIv : List (EReal × EReal) :=
      if ⊥ < p (rIdx ⟨0, hk_pos⟩) then [(⊥, p (rIdx ⟨0, hk_pos⟩))] else []
    let midIvs : List (EReal × EReal) :=
      (List.finRange (k - 1)).map fun j ↦
        (q (rIdx ⟨j.1, by omega⟩), p (rIdx ⟨j.1 + 1, by omega⟩))
    let rightIv : List (EReal × EReal) :=
      if q (rIdx ⟨k - 1, by omega⟩) < ⊤ then [(q (rIdx ⟨k - 1, by omega⟩), ⊤)] else []
    let ivs : List (EReal × EReal) := leftIv ++ midIvs ++ rightIv
    have hleft_not0 : ⊥ < p (rIdx ⟨0, hk_pos⟩) → (0 : Fin (d + 1)) ∉ R := by
      intro hlt h0mem
      have h0_ne : (G 0).Nonempty := (hR_mem 0).mp h0mem
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp h0mem
      have hj0 : j = ⟨0, hk_pos⟩ := by
        by_contra hj_ne
        have hj_gt : (⟨0, hk_pos⟩ : Fin k) < j :=
          Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj_ne))
        have hlt_fin : rIdx ⟨0, hk_pos⟩ < rIdx j := hrIdx_mono hj_gt
        dsimp only [rIdx] at hlt_fin
        rw [hj] at hlt_fin
        exact Fin.not_lt_zero _ hlt_fin
      dsimp only [rIdx] at hlt
      rw [← hj0, hj, hp0 h0_ne] at hlt
      exact not_lt_bot hlt
    have hright_notd : q (rIdx ⟨k - 1, by omega⟩) < ⊤ → Fin.last d ∉ R := by
      intro hlt hdmem
      have hd_ne : (G (Fin.last d)).Nonempty := (hR_mem (Fin.last d)).mp hdmem
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hdmem
      have hjk : j = ⟨k - 1, by omega⟩ := by
        by_contra hj_ne
        have hj_lt : j < ⟨k - 1, by omega⟩ := by
          apply Fin.lt_def.mpr
          have h1 : j.1 < k := j.2
          have h2 : j.1 ≠ k - 1 := fun hv ↦ hj_ne (Fin.ext hv)
          dsimp only
          omega
        have hlt_fin : rIdx j < rIdx ⟨k - 1, by omega⟩ := hrIdx_mono hj_lt
        dsimp only [rIdx] at hlt_fin
        rw [hj] at hlt_fin
        exact not_le_of_gt hlt_fin (Fin.le_last _)
      dsimp only [rIdx] at hlt
      rw [← hjk, hj, hqd hd_ne] at hlt
      exact not_top_lt hlt
    have hlen_le : ivs.length ≤ d := by
      have hnodupR : R.Nodup := hR_pair.imp ne_of_lt
      have hsub_inner : (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).length ≤ d - 1 := by
        have h0d : (0 : Fin (d + 1)) ≠ Fin.last d := by
          intro h0
          have := congrArg Fin.val h0
          simp at this
          exact (NeZero.ne d) this.symm
        let Lf := R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d
        have hnodupLf : Lf.Nodup := hnodupR.filter _
        have hlenLf : Lf.toFinset.card = Lf.length := List.toFinset_card_of_nodup hnodupLf
        have hsubLf : Lf.toFinset ⊆ ({0, Fin.last d} : Finset (Fin (d + 1)))ᶜ := by
          intro x hx
          simp only [Lf, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
          simp [hx.2.1, hx.2.2]
        have hfcard : (({0, Fin.last d} : Finset (Fin (d + 1)))ᶜ).card = d - 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair h0d]
          have hd1 : 1 ≤ d := NeZero.one_le
          omega
        calc Lf.length = Lf.toFinset.card := hlenLf.symm
          _ ≤ (({0, Fin.last d} : Finset (Fin (d + 1)))ᶜ).card := Finset.card_le_card hsubLf
          _ = d - 1 := hfcard
      have hk_bound :
          k + (if ⊥ < p (rIdx ⟨0, hk_pos⟩) then 1 else 0) +
            (if q (rIdx ⟨k - 1, by omega⟩) < ⊤ then 1 else 0) ≤ d + 1 := by
        have hk_split : k ≤ (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).length +
            (if (0 : Fin (d + 1)) ∈ R then 1 else 0) +
            (if Fin.last d ∈ R then 1 else 0) := by
          let sR : Finset (Fin (d + 1)) := R.toFinset
          have hsR_card : sR.card = k := List.toFinset_card_of_nodup hnodupR
          let sInner : Finset (Fin (d + 1)) :=
            (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).toFinset
          have hsInner_le : sInner.card ≤ (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).length :=
            List.toFinset_card_le _
          let s0 : Finset (Fin (d + 1)) := if (0 : Fin (d + 1)) ∈ R then {0} else ∅
          let sd : Finset (Fin (d + 1)) := if Fin.last d ∈ R then {Fin.last d} else ∅
          have hsub_s : sR ⊆ (sInner ∪ s0) ∪ sd := by
            intro x hx
            rw [List.mem_toFinset] at hx
            by_cases hx0 : x = 0
            · subst hx0
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [s0, hx]))
            · by_cases hxd : x = Fin.last d
              · subst hxd
                exact Finset.mem_union_right _ (by simp [sd, hx])
              · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
                simp [sInner, hx, hx0, hxd]
          have hcard_u : sR.card ≤ sInner.card + s0.card + sd.card := by
            calc sR.card ≤ ((sInner ∪ s0) ∪ sd).card := Finset.card_le_card hsub_s
              _ ≤ (sInner ∪ s0).card + sd.card := Finset.card_union_le _ _
              _ ≤ sInner.card + s0.card + sd.card :=
                  Nat.add_le_add_right (Finset.card_union_le _ _) _
          have hs0_c : s0.card = if (0 : Fin (d + 1)) ∈ R then 1 else 0 := by
            dsimp only [s0]; split_ifs <;> simp
          have hsd_c : sd.card = if Fin.last d ∈ R then 1 else 0 := by
            dsimp only [sd]; split_ifs <;> simp
          omega
        have hl0 : (if ⊥ < p (rIdx ⟨0, hk_pos⟩) then 1 else 0) +
            (if (0 : Fin (d + 1)) ∈ R then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2
          · exact False.elim (hleft_not0 h1 h2)
          · omega
          · omega
          · omega
        have hrd : (if q (rIdx ⟨k - 1, by omega⟩) < ⊤ then 1 else 0) +
            (if Fin.last d ∈ R then 1 else 0) ≤ 1 := by
          split_ifs with h1 h2
          · exact False.elim (hright_notd h1 h2)
          · omega
          · omega
          · omega
        have hd1 : 1 ≤ d := NeZero.one_le
        omega
      have hl_len : leftIv.length = if ⊥ < p (rIdx ⟨0, hk_pos⟩) then 1 else 0 := by
        dsimp only [leftIv]; split_ifs <;> simp
      have hr_len : rightIv.length = if q (rIdx ⟨k - 1, by omega⟩) < ⊤ then 1 else 0 := by
        dsimp only [rightIv]; split_ifs <;> simp
      dsimp only [ivs, midIvs]
      rw [List.length_append, List.length_append, List.length_map, List.length_finRange,
        hl_len, hr_len]
      omega
    have hp_not_top : ∀ j : Fin k, p (rIdx j) < ⊤ := by
      intro j
      rcases hrIdx_ne j with ⟨x, hx⟩
      exact lt_of_le_of_lt (sInf_le ⟨x, hx, rfl⟩) (EReal.coe_lt_top x)
    have hq_not_bot : ∀ j : Fin k, ⊥ < q (rIdx j) := by
      intro j
      rcases hrIdx_ne j with ⟨x, hx⟩
      exact lt_of_lt_of_le (EReal.bot_lt_coe x) (le_sSup ⟨x, hx, rfl⟩)
    have hivs_valid : ∀ pair ∈ ivs,
        pair.1 ≤ pair.2 ∧ (closedERealInterval pair.1 pair.2).Nonempty := by
      intro pair hmem
      simp only [ivs, List.mem_append] at hmem
      rcases hmem with (hmemL | hmemM) | hmemR
      · dsimp only [leftIv] at hmemL
        split_ifs at hmemL with hlt
        · simp only [List.mem_singleton] at hmemL
          subst hmemL
          have htop := hp_not_top ⟨0, hk_pos⟩
          induction hp_val : p (rIdx ⟨0, hk_pos⟩) using EReal.rec with
          | bot => rw [hp_val] at hlt; exact False.elim (not_lt_bot hlt)
          | top => rw [hp_val] at htop; exact False.elim (not_top_lt htop)
          | coe u => exact ⟨bot_le, ⟨u, bot_le, le_rfl⟩⟩
        · exact False.elim (List.not_mem_nil hmemL)
      · simp only [midIvs, List.mem_map, List.mem_finRange, true_and] at hmemM
        rcases hmemM with ⟨j, rfl⟩
        have hle := hqp_le (rIdx ⟨j.1, by omega⟩) (rIdx ⟨j.1 + 1, by omega⟩)
          (hrIdx_mono (Fin.lt_def.mpr (Nat.lt_succ_self j.1)))
          (hrIdx_ne ⟨j.1, by omega⟩) (hrIdx_ne ⟨j.1 + 1, by omega⟩)
        have hbot := hq_not_bot ⟨j.1, by omega⟩
        have htop := lt_of_le_of_lt hle (hp_not_top ⟨j.1 + 1, by omega⟩)
        induction hq_val : q (rIdx ⟨j.1, by omega⟩) using EReal.rec with
        | bot => rw [hq_val] at hbot; exact False.elim (not_lt_bot hbot)
        | top => rw [hq_val] at htop; exact False.elim (not_top_lt htop)
        | coe u =>
            rw [hq_val] at hle
            exact ⟨hle, ⟨u, le_rfl, hle⟩⟩
      · dsimp only [rightIv] at hmemR
        split_ifs at hmemR with hlt
        · simp only [List.mem_singleton] at hmemR
          subst hmemR
          have hbot := hq_not_bot ⟨k - 1, by omega⟩
          induction hq_val : q (rIdx ⟨k - 1, by omega⟩) using EReal.rec with
          | bot => rw [hq_val] at hbot; exact False.elim (not_lt_bot hbot)
          | top => rw [hq_val] at hlt; exact False.elim (not_top_lt hlt)
          | coe u => exact ⟨le_top, ⟨u, le_rfl, le_top⟩⟩
        · exact False.elim (List.not_mem_nil hmemR)
    have hivs_pair : ivs.Pairwise (fun u v ↦ u.2 < v.1) := by
      have hmid_pair : midIvs.Pairwise (fun u v ↦ u.2 < v.1) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange (k - 1)).imp ?_
        intro i j hij
        dsimp only
        have h1 := (hpq_char (rIdx ⟨i.1 + 1, by omega⟩) (hrIdx_ne ⟨i.1 + 1, by omega⟩)).1
        have hj1 := (hpq_char (rIdx ⟨j.1, by omega⟩) (hrIdx_ne ⟨j.1, by omega⟩)).1
        rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by exact hij) with heq | hlt_ij
        · have hidx : (⟨i.1 + 1, by omega⟩ : Fin k) = ⟨j.1, by omega⟩ := Fin.ext heq
          rwa [hidx]
        · exact lt_of_lt_of_le h1 (le_trans (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_ij))
            (hrIdx_ne _) (hrIdx_ne _)) hj1.le)
      have hL_pair : leftIv.Pairwise (fun u v ↦ u.2 < v.1) := by
        dsimp only [leftIv]; split_ifs <;> simp
      have hR_pair' : rightIv.Pairwise (fun u v ↦ u.2 < v.1) := by
        dsimp only [rightIv]; split_ifs <;> simp
      have hLM : ∀ u ∈ leftIv, ∀ v ∈ midIvs, u.2 < v.1 := by
        intro u hu v hv
        dsimp only [leftIv] at hu
        split_ifs at hu with hlt
        · simp only [List.mem_singleton] at hu
          subst hu
          simp only [midIvs, List.mem_map, List.mem_finRange, true_and] at hv
          rcases hv with ⟨j, rfl⟩
          have h0 : p (rIdx ⟨0, hk_pos⟩) < q (rIdx ⟨0, hk_pos⟩) :=
            (hpq_char _ (hrIdx_ne ⟨0, hk_pos⟩)).1
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · have hidx : (⟨j.1, by omega⟩ : Fin k) = ⟨0, hk_pos⟩ := Fin.ext hj0
            rwa [hidx]
          · exact lt_of_lt_of_le h0 (le_trans
              (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hjpos)) (hrIdx_ne _) (hrIdx_ne _))
              (hpq_char _ (hrIdx_ne ⟨j.1, by omega⟩)).1.le)
        · exact False.elim (List.not_mem_nil hu)
      have hMR : ∀ u ∈ midIvs, ∀ v ∈ rightIv, u.2 < v.1 := by
        intro u hu v hv
        dsimp only [rightIv] at hv
        split_ifs at hv with hlt
        · simp only [List.mem_singleton] at hv
          subst hv
          simp only [midIvs, List.mem_map, List.mem_finRange, true_and] at hu
          rcases hu with ⟨j, rfl⟩
          have hlast : p (rIdx ⟨k - 1, by omega⟩) < q (rIdx ⟨k - 1, by omega⟩) :=
            (hpq_char _ (hrIdx_ne ⟨k - 1, by omega⟩)).1
          rcases eq_or_lt_of_le (show j.1 + 1 ≤ k - 1 by omega) with heq | hlt_jk
          · have hidx : (⟨j.1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext heq
            rwa [hidx]
          · exact lt_of_le_of_lt (le_trans
              (hpq_char _ (hrIdx_ne ⟨j.1 + 1, by omega⟩)).1.le
              (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_jk)) (hrIdx_ne _) (hrIdx_ne _))) hlast
        · exact False.elim (List.not_mem_nil hv)
      have hLR : ∀ u ∈ leftIv, ∀ v ∈ rightIv, u.2 < v.1 := by
        intro u hu v hv
        dsimp only [leftIv] at hu
        dsimp only [rightIv] at hv
        split_ifs at hu hv with hl hr
        · simp only [List.mem_singleton] at hu hv
          subst hu hv
          have h0 : p (rIdx ⟨0, hk_pos⟩) < q (rIdx ⟨0, hk_pos⟩) :=
            (hpq_char _ (hrIdx_ne ⟨0, hk_pos⟩)).1
          rcases eq_or_lt_of_le (show 0 ≤ k - 1 by omega) with heq | hlt_0k
          · have hidx : (⟨0, hk_pos⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext heq
            rwa [← hidx]
          · exact lt_of_lt_of_le h0 (le_trans
              (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_0k)) (hrIdx_ne _) (hrIdx_ne _))
              (hpq_char _ (hrIdx_ne ⟨k - 1, by omega⟩)).1.le)
        · exact False.elim (List.not_mem_nil hv)
        · exact False.elim (List.not_mem_nil hu)
        · exact False.elim (List.not_mem_nil hu)
      dsimp only [ivs]
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hL_pair, hmid_pair, hLM⟩, hR_pair', ?_⟩
      intro u hu v hv
      rw [List.mem_append] at hu
      exact hu.elim (fun h ↦ hLR u h v hv) (fun h ↦ hMR u h v hv)
    refine ⟨ivs.length, hlen_le, fun i ↦ (ivs.get i).1, fun i ↦ (ivs.get i).2,
      fun i ↦ (hivs_valid _ (List.get_mem ivs i)).1,
      fun i ↦ (hivs_valid _ (List.get_mem ivs i)).2,
      fun i j hij ↦ List.pairwise_iff_get.mp hivs_pair i j hij, ?_⟩
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, mem_closedERealInterval_iff]
    constructor
    · intro hx_not
      have hx_not_idx :
          ∀ j : Fin k, ¬ (p (rIdx j) < (x : EReal) ∧ (x : EReal) < q (rIdx j)) := by
        intro j hmem_j
        apply hx_not (rIdx j)
        rw [(hpq_char (rIdx j) (hrIdx_ne j)).2]
        exact hmem_j
      by_cases hx_lo : (x : EReal) ≤ p (rIdx ⟨0, hk_pos⟩)
      · have hlt_bot : ⊥ < p (rIdx ⟨0, hk_pos⟩) := lt_of_lt_of_le (EReal.bot_lt_coe x) hx_lo
        have hmem_ivs : (⊥, p (rIdx ⟨0, hk_pos⟩)) ∈ ivs := by
          dsimp only [ivs, leftIv]
          simp [hlt_bot]
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem_ivs
        exact ⟨i, by rw [hi]; exact ⟨bot_le, hx_lo⟩⟩
      · by_cases hx_hi : q (rIdx ⟨k - 1, by omega⟩) ≤ (x : EReal)
        · have hlt_top : q (rIdx ⟨k - 1, by omega⟩) < ⊤ :=
            lt_of_le_of_lt hx_hi (EReal.coe_lt_top x)
          have hmem_ivs : (q (rIdx ⟨k - 1, by omega⟩), ⊤) ∈ ivs := by
            dsimp only [ivs, rightIv]
            simp [hlt_top]
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem_ivs
          exact ⟨i, by rw [hi]; exact ⟨hx_hi, le_top⟩⟩
        · push Not at hx_lo hx_hi
          let S_lt : Finset (Fin k) := Finset.univ.filter fun j ↦ p (rIdx j) < (x : EReal)
          have hS_ne : S_lt.Nonempty :=
            ⟨⟨0, hk_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lo⟩⟩
          let j₀ : Fin k := S_lt.max' hS_ne
          have hj₀_lt : p (rIdx j₀) < (x : EReal) :=
            (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
          have hj₀_q : q (rIdx j₀) ≤ (x : EReal) := by
            by_contra! hgt
            exact hx_not_idx j₀ ⟨hj₀_lt, hgt⟩
          have hj₀_not_last : j₀.1 < k - 1 := by
            by_contra! hge
            have heq : j₀ = ⟨k - 1, by omega⟩ := Fin.ext (by
              have hj2 : j₀.1 < k := j₀.2
              dsimp only
              omega)
            rw [heq] at hj₀_q
            exact not_lt_of_ge hj₀_q hx_hi
          have hj₁_ge : (x : EReal) ≤ p (rIdx ⟨j₀.1 + 1, by omega⟩) := by
            by_contra! hlt_next
            have hmem_next : (⟨j₀.1 + 1, by omega⟩ : Fin k) ∈ S_lt :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_next⟩
            have hle_max := Finset.le_max' S_lt _ hmem_next
            rw [Fin.le_def] at hle_max
            dsimp only at hle_max
            have hj₀_eq : (S_lt.max' hS_ne).1 = j₀.1 := rfl
            omega
          have hmem_mid :
              (q (rIdx ⟨j₀.1, j₀.2⟩), p (rIdx ⟨j₀.1 + 1, by omega⟩)) ∈ midIvs := by
            simp only [midIvs, List.mem_map, List.mem_finRange, true_and]
            exact ⟨⟨j₀.1, hj₀_not_last⟩, rfl⟩
          have hmem_ivs : (q (rIdx j₀), p (rIdx ⟨j₀.1 + 1, by omega⟩)) ∈ ivs :=
            List.mem_append_left _ (List.mem_append_right _ hmem_mid)
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem_ivs
          exact ⟨i, by rw [hi]; exact ⟨hj₀_q, hj₁_ge⟩⟩
    · rintro ⟨i, hx_lo, hx_hi⟩ r hx_r
      have hr_ne : (G r).Nonempty := ⟨x, hx_r⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((hR_mem r).mpr hr_ne)
      rw [(hpq_char (rIdx j) hr_ne).2] at hx_r
      rcases hx_r with ⟨hp_x, hx_q⟩
      have hmem_ivs : ivs.get i ∈ ivs := List.get_mem ivs i
      simp only [ivs, List.mem_append] at hmem_ivs
      rcases hmem_ivs with (hmemL | hmemM) | hmemR
      · dsimp only [leftIv] at hmemL
        split_ifs at hmemL with hlt
        · simp only [List.mem_singleton] at hmemL
          rw [hmemL] at hx_hi
          have hp_le : p (rIdx ⟨0, hk_pos⟩) ≤ p (rIdx j) := by
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
            · have hidx : j = ⟨0, hk_pos⟩ := Fin.ext hj0
              rw [hidx]
            · exact le_trans (hpq_char _ (hrIdx_ne ⟨0, hk_pos⟩)).1.le
                (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hjpos)) (hrIdx_ne _) (hrIdx_ne _))
          exact not_lt_of_ge (le_trans hx_hi hp_le) hp_x
        · exact List.not_mem_nil hmemL
      · simp only [midIvs, List.mem_map, List.mem_finRange, true_and] at hmemM
        rcases hmemM with ⟨m, hm_eq⟩
        have hm1_eq : q (rIdx ⟨m.1, by omega⟩) = (ivs.get i).1 := by
          simpa only [ivs, midIvs] using congrArg Prod.fst hm_eq
        have hm2_eq : p (rIdx ⟨m.1 + 1, by omega⟩) = (ivs.get i).2 := by
          simpa only [ivs, midIvs] using congrArg Prod.snd hm_eq
        rw [← hm1_eq] at hx_lo
        rw [← hm2_eq] at hx_hi
        by_cases hjm : j.1 ≤ m.1
        · have hq_le : q (rIdx j) ≤ q (rIdx ⟨m.1, by omega⟩) := by
            rcases eq_or_lt_of_le hjm with heq | hlt_jm
            · have hidx : j = ⟨m.1, by omega⟩ := Fin.ext heq
              rw [hidx]
            · exact le_trans
                (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_jm)) (hrIdx_ne _) (hrIdx_ne _))
                (hpq_char _ (hrIdx_ne ⟨m.1, by omega⟩)).1.le
          exact not_lt_of_ge (le_trans hq_le hx_lo) hx_q
        · have hm1 : m.1 + 1 ≤ j.1 := by omega
          have hp_le : p (rIdx ⟨m.1 + 1, by omega⟩) ≤ p (rIdx j) := by
            rcases eq_or_lt_of_le hm1 with heq | hlt_mj
            · have hidx : (⟨m.1 + 1, by omega⟩ : Fin k) = j := Fin.ext heq
              rw [hidx]
            · exact le_trans (hpq_char _ (hrIdx_ne ⟨m.1 + 1, by omega⟩)).1.le
                (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_mj)) (hrIdx_ne _) (hrIdx_ne _))
          exact not_lt_of_ge (le_trans hx_hi hp_le) hp_x
      · dsimp only [rightIv] at hmemR
        split_ifs at hmemR with hlt
        · simp only [List.mem_singleton] at hmemR
          rw [hmemR] at hx_lo
          have hq_le : q (rIdx j) ≤ q (rIdx ⟨k - 1, by omega⟩) := by
            rcases eq_or_lt_of_le (show j.1 ≤ k - 1 by omega) with heq | hlt_jk
            · have hidx : j = ⟨k - 1, by omega⟩ := Fin.ext heq
              rw [hidx]
            · exact le_trans
                (hqp_le _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_jk)) (hrIdx_ne _) (hrIdx_ne _))
                (hpq_char _ (hrIdx_ne ⟨k - 1, by omega⟩)).1.le
          exact not_lt_of_ge (le_trans hq_le hx_lo) hx_q
        · exact List.not_mem_nil hmemR

/-- If an idempotent `d × d` real matrix has rank `0`, it is `0`; if it has rank `d`, it is `1`. -/
lemma eq_zero_or_eq_one_of_idem_rank {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M * M = M) :
    (M.rank = 0 → M = 0) ∧ (M.rank = d → M = 1) := by
  constructor
  · intro hr0
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero] at hr0
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    have hv : Matrix.toEuclideanLin M v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [← hr0]
      exact LinearMap.mem_range_self _ v
    simpa using hv
  · intro hrd
    have hrng : LinearMap.range (Matrix.toEuclideanLin M) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrd, finrank_euclideanSpace_fin]
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    have hv : v ∈ LinearMap.range (Matrix.toEuclideanLin M) := by
      rw [hrng]
      trivial
    rcases hv with ⟨u, rfl⟩
    rw [← toEuclideanLin_mul_apply_st, hM, toEuclideanLin_one_apply_st]

/-- **Spectral Theorem for Nonuniform `μ`-Dichotomy** (`d ≥ 1`):
`Σ_NμD(A)` is a union of `m ≤ d` nonempty closed extended-real intervals `[a_i, b_i]` with
`a_i ≤ b_i < a_{i + 1}`, satisfying items `(i)`–`(iv)` of Theorem 3.11. -/
theorem spectral_theorem_nmuD {d : ℕ} [NeZero d] (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    (∃ (m : ℕ) (_ : m ≤ d) (a b : Fin m → EReal),
      (∀ i : Fin m, a i ≤ b i) ∧
      (∀ i : Fin m, (closedERealInterval (a i) (b i)).Nonempty) ∧
      (∀ i j : Fin m, i < j → b i < a j) ∧
      nmuSpectrum μ A = ⋃ i : Fin m, closedERealInterval (a i) (b i) ∧
      (∀ ε : ℝ, HasNMuBoundedGrowth μ ε A →
        ∃ hm : 0 < m, a ⟨0, hm⟩ ≠ ⊥ ∧ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≠ ⊤)) ∧
    (∀ γ ∈ nmuResolvent μ A,
      ∃! P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsNMuDProj μ (weightedSystem μ γ A) P) ∧
    (∀ γ ∈ nmuResolvent μ A, ∀ ζ ∈ nmuResolvent μ A,
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsNMuDProj μ (weightedSystem μ γ A) P →
        AdmitsNMuDProj μ (weightedSystem μ ζ A) Q →
        (P = Q ↔ connectedComponentIn (nmuResolvent μ A) γ =
          connectedComponentIn (nmuResolvent μ A) ζ)) ∧
    (∀ γ ∈ nmuResolvent μ A, ∀ ζ ∈ nmuResolvent μ A,
      connectedComponentIn (nmuResolvent μ A) γ ≠
        connectedComponentIn (nmuResolvent μ A) ζ → γ < ζ →
      unstableManifold (weightedSystem μ ζ A) ⊂ unstableManifold (weightedSystem μ γ A) ∧
        stableManifold (weightedSystem μ γ A) ⊂ stableManifold (weightedSystem μ ζ A)) := by
  have hItem1 : ∀ γ ∈ nmuResolvent μ A,
      ∃! P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsNMuDProj μ (weightedSystem μ γ A) P := by
    intro γ hγ
    rw [mem_nmuResolvent_iff, admitsNMuD_iff] at hγ
    rcases hγ with ⟨P, hP⟩
    refine ⟨P, hP, fun Q hQ ↦ ?_⟩
    have hUPP := (splitting_and_usp_upp_of_nmuD hP).2.2.2.2.2
    exact hasUPP_iff.mp hUPP Q P hQ.to_admitsSNMuDProj hP.to_admitsSNMuDProj
  have hItem2 : ∀ γ ∈ nmuResolvent μ A, ∀ ζ ∈ nmuResolvent μ A,
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsNMuDProj μ (weightedSystem μ γ A) P →
        AdmitsNMuDProj μ (weightedSystem μ ζ A) Q →
        (P = Q ↔ connectedComponentIn (nmuResolvent μ A) γ =
          connectedComponentIn (nmuResolvent μ A) ζ) := by
    intro γ hγ ζ hζ P Q hP hQ
    rw [connectedComponentIn_eq_iff_Icc_subset hγ hζ]
    constructor
    · rintro rfl
      intro η ⟨hmin, hmax⟩
      rw [mem_nmuResolvent_iff, admitsNMuD_iff]
      rcases le_total γ ζ with hle | hge
      · rw [min_eq_left hle] at hmin
        rw [max_eq_right hle] at hmax
        exact ⟨P, (admitsProj_weightedSystem_of_Icc hmin hmax).2.1 hP hQ⟩
      · rw [min_eq_right hge] at hmin
        rw [max_eq_left hge] at hmax
        exact ⟨P, (admitsProj_weightedSystem_of_Icc hmin hmax).2.1 hQ hP⟩
    · intro hsub
      exact (manifolds_eq_of_interval_subset_nmuResolvent Set.ordConnected_Icc hsub
        ⟨min_le_left γ ζ, le_max_left γ ζ⟩ ⟨min_le_right γ ζ, le_max_right γ ζ⟩).2.2 P Q hP hQ
  have hItem3 : ∀ γ ∈ nmuResolvent μ A, ∀ ζ ∈ nmuResolvent μ A,
      connectedComponentIn (nmuResolvent μ A) γ ≠
        connectedComponentIn (nmuResolvent μ A) ζ → γ < ζ →
      unstableManifold (weightedSystem μ ζ A) ⊂ unstableManifold (weightedSystem μ γ A) ∧
        stableManifold (weightedSystem μ γ A) ⊂ stableManifold (weightedSystem μ ζ A) := by
    intro γ hγ ζ hζ hgap_ne hlt
    rcases admitsNMuD_iff.mp (mem_nmuResolvent_iff.mp hγ) with ⟨Pγ, hPγ⟩
    rcases admitsNMuD_iff.mp (mem_nmuResolvent_iff.mp hζ) with ⟨Pζ, hPζ⟩
    have hPQ_ne : Pγ ≠ Pζ := fun heq ↦ hgap_ne ((hItem2 γ hγ ζ hζ Pγ Pζ hPγ hPζ).mp heq)
    have htfae := nmu_manifold_inter_spectrum_rank_tfae hlt hPγ hPζ
    have hrk_S : Module.finrank ℝ (stableSubmodule (weightedSystem μ γ A) 0) <
        Module.finrank ℝ (stableSubmodule (weightedSystem μ ζ A) 0) :=
      (htfae.out 5 3).mp hPQ_ne
    have hrk_U : Module.finrank ℝ (unstableSubmodule (weightedSystem μ ζ A) 0) <
        Module.finrank ℝ (unstableSubmodule (weightedSystem μ γ A) 0) :=
      (htfae.out 5 4).mp hPQ_ne
    refine ⟨Set.ssubset_iff_subset_ne.mpr ⟨unstableManifold_weightedSystem_anti hlt.le, ?_⟩,
      Set.ssubset_iff_subset_ne.mpr ⟨stableManifold_weightedSystem_mono hlt.le, ?_⟩⟩
    · intro heq_U
      have hsub_eq : unstableSubmodule (weightedSystem μ ζ A) 0 =
          unstableSubmodule (weightedSystem μ γ A) 0 := by
        ext v
        rw [mem_unstableSubmodule_iff, mem_unstableSubmodule_iff]
        exact Set.ext_iff.mp heq_U (0, v)
      rw [hsub_eq] at hrk_U
      exact lt_irrefl _ hrk_U
    · intro heq_S
      have hsub_eq : stableSubmodule (weightedSystem μ γ A) 0 =
          stableSubmodule (weightedSystem μ ζ A) 0 := by
        ext v
        rw [mem_stableSubmodule_iff, mem_stableSubmodule_iff]
        exact Set.ext_iff.mp heq_S (0, v)
      rw [hsub_eq] at hrk_S
      exact lt_irrefl _ hrk_S
  let G : Fin (d + 1) → Set ℝ := fun r ↦
    {γ : ℝ | ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ,
      AdmitsNMuDProj μ (weightedSystem μ γ A) P ∧ (P 0).rank = r.1}
  have hG_union : (⋃ r : Fin (d + 1), G r) = nmuResolvent μ A := by
    ext γ
    simp only [Set.mem_iUnion, G, mem_nmuResolvent_iff, admitsNMuD_iff]
    constructor
    · rintro ⟨_, P, hP, _⟩
      exact ⟨P, hP⟩
    · rintro ⟨P, hP⟩
      have hrk : (P 0).rank ≤ d := by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
        simpa [finrank_euclideanSpace_fin] using
          Submodule.finrank_le (LinearMap.range (Matrix.toEuclideanLin (P 0)))
      exact ⟨⟨(P 0).rank, Nat.lt_succ_of_le hrk⟩, P, hP, rfl⟩
  have hG_open : ∀ r : Fin (d + 1), IsOpen (G r) := by
    intro r
    rw [isOpen_iff_forall_mem_open]
    rintro γ ⟨P, hP, hrk⟩
    obtain ⟨ε, hε, hnhd⟩ := exists_nhds_admitsNMuDProj_weightedSystem hP
    exact ⟨Set.Ioo (γ - ε) (γ + ε), fun ζ hζ ↦ ⟨P, hnhd ζ hζ, hrk⟩,
      isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  have hG_ord : ∀ r : Fin (d + 1), (G r).OrdConnected := by
    intro r
    rw [Set.ordConnected_iff]
    rintro γ ⟨Pγ, hPγ, hrγ⟩ ζ ⟨Pζ, hPζ, hrζ⟩ hle η ⟨hγη, hηζ⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have : η = γ := by linarith
      subst this
      exact ⟨Pγ, hPγ, hrγ⟩
    · have hPQ : Pγ = Pζ := by
        by_contra hne
        have hlt_rk := ((nmu_manifold_inter_spectrum_rank_tfae hlt hPγ hPζ).out 5 3).mp hne
        have hsp_γ := splitting_and_usp_upp_of_nmuD hPγ
        have hsp_ζ := splitting_and_usp_upp_of_nmuD hPζ
        have h1 : Module.finrank ℝ (stableSubmodule (weightedSystem μ γ A) 0) = (Pγ 0).rank := by
          have hsub : stableSubmodule (weightedSystem μ γ A) 0 =
              LinearMap.range (Matrix.toEuclideanLin (Pγ 0)) := by
            ext v
            rw [mem_stableSubmodule_iff, ← hsp_γ.1, mem_projectorImageManifold_iff]
          rw [hsub, Matrix.rank_eq_finrank_range_toEuclideanLin]
        have h2 : Module.finrank ℝ (stableSubmodule (weightedSystem μ ζ A) 0) = (Pζ 0).rank := by
          have hsub : stableSubmodule (weightedSystem μ ζ A) 0 =
              LinearMap.range (Matrix.toEuclideanLin (Pζ 0)) := by
            ext v
            rw [mem_stableSubmodule_iff, ← hsp_ζ.1, mem_projectorImageManifold_iff]
          rw [hsub, Matrix.rank_eq_finrank_range_toEuclideanLin]
        omega
      subst hPQ
      exact ⟨Pγ, (admitsProj_weightedSystem_of_Icc hγη hηζ).2.1 hPγ hPζ, hrγ⟩
  have hG_strict : ∀ r₁ r₂ : Fin (d + 1), r₁ < r₂ → ∀ x ∈ G r₁, ∀ y ∈ G r₂, x < y := by
    rintro r₁ r₂ hrlt x ⟨Px, hPx, hrx⟩ y ⟨Py, hPy, hry⟩
    by_contra! hyx
    rcases eq_or_lt_of_le hyx with heq_yx | hlt_yx
    · subst heq_yx
      have hPQ := (hItem1 y (mem_nmuResolvent_iff.mpr (admitsNMuD_iff.mpr ⟨Px, hPx⟩))).unique
        hPx hPy
      subst hPQ
      rw [hrx] at hry
      exact (Fin.ne_of_lt hrlt) (Fin.ext hry)
    · have hsub_le : stableSubmodule (weightedSystem μ y A) 0 ≤
          stableSubmodule (weightedSystem μ x A) 0 := by
        intro v hv
        rw [mem_stableSubmodule_iff] at hv ⊢
        exact stableManifold_weightedSystem_mono hlt_yx.le hv
      have hfin_le := Submodule.finrank_mono hsub_le
      have hsp_x := splitting_and_usp_upp_of_nmuD hPx
      have hsp_y := splitting_and_usp_upp_of_nmuD hPy
      have h1 : Module.finrank ℝ (stableSubmodule (weightedSystem μ x A) 0) = (Px 0).rank := by
        have hs : stableSubmodule (weightedSystem μ x A) 0 =
            LinearMap.range (Matrix.toEuclideanLin (Px 0)) := by
          ext v
          rw [mem_stableSubmodule_iff, ← hsp_x.1, mem_projectorImageManifold_iff]
        rw [hs, Matrix.rank_eq_finrank_range_toEuclideanLin]
      have h2 : Module.finrank ℝ (stableSubmodule (weightedSystem μ y A) 0) = (Py 0).rank := by
        have hs : stableSubmodule (weightedSystem μ y A) 0 =
            LinearMap.range (Matrix.toEuclideanLin (Py 0)) := by
          ext v
          rw [mem_stableSubmodule_iff, ← hsp_y.1, mem_projectorImageManifold_iff]
        rw [hs, Matrix.rank_eq_finrank_range_toEuclideanLin]
      rw [h1, h2, hrx, hry] at hfin_le
      exact not_lt_of_ge hfin_le (Fin.lt_def.mp hrlt)
  have hG_low : IsLowerSet (G 0) := by
    rintro x y hyx ⟨Px, hPx, hrx⟩
    have hPx_eq : Px = (fun _ ↦ 0) := by
      ext n : 1
      have hrn : (Px n).rank = 0 := by
        rw [hPx.to_admitsSNMuDProj.isInvariantProjector.rank_eq n 0, hrx]
        rfl
      exact (eq_zero_or_eq_one_of_idem_rank
        (hPx.to_admitsSNMuDProj.isInvariantProjector.idem n)).1 hrn
    subst hPx_eq
    rw [admitsNMuDProj_iff] at hPx
    rcases hPx with ⟨α, β, θ, ν, hDx⟩
    rw [admitsNMuDWith_iff] at hDx
    rcases hDx with ⟨hα, hβ, hθ, hν, hαθ, hβν, K, hBx⟩
    rw [hasDichotomyBounds_iff] at hBx
    rcases hBx with ⟨hP0_x, hK, _, hbwd⟩
    have hP0_A : IsInvariantProjector A (fun _ ↦ 0) :=
      isInvariantProjector_weightedSystem_iff.mp hP0_x
    have hPy : AdmitsNMuDProj μ (weightedSystem μ y A) (fun _ ↦ 0) := by
      rw [admitsNMuDProj_iff]
      refine ⟨α, β, θ, ν, admitsNMuDWith_iff.mpr ⟨hα, hβ, hθ, hν, hαθ, hβν, K, ?_⟩⟩
      rw [hasDichotomyBounds_iff]
      refine ⟨isInvariantProjector_weightedSystem_iff.mpr hP0_A, hK, fun k n _ ↦ ?_,
        fun k n hkn ↦ ?_⟩
      · simp only [mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) _))
          (Real.rpow_nonneg (μ.nonneg n) _)
      · rw [bwdComplEvol_weightedSystem_shift μ x y hP0_A hkn, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
        have hrpow : (μ k / μ n) ^ (x - y) ≤ 1 := by
          have hexp_ge : (0 : ℝ) ≤ x - y := sub_nonneg.mpr hyx
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n) (μ.div_le_one_of_ge hkn) hexp_ge
        calc (μ k / μ n) ^ (x - y) * ‖bwdComplEvol (weightedSystem μ x A) (fun _ ↦ 0) k n‖
            ≤ 1 * (K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)) :=
              mul_le_mul hrpow (hbwd k n hkn) (norm_nonneg _) zero_le_one
          _ = K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν) := one_mul _
    exact ⟨fun _ ↦ 0, hPy, Matrix.rank_zero⟩
  have hG_up : IsUpperSet (G (Fin.last d)) := by
    rintro x y hxy ⟨Px, hPx, hrx⟩
    have hPx_eq : Px = (fun _ ↦ 1) := by
      ext n : 1
      have hrn : (Px n).rank = d := by
        rw [hPx.to_admitsSNMuDProj.isInvariantProjector.rank_eq n 0, hrx]
        rfl
      exact (eq_zero_or_eq_one_of_idem_rank
        (hPx.to_admitsSNMuDProj.isInvariantProjector.idem n)).2 hrn
    subst hPx_eq
    rw [admitsNMuDProj_iff] at hPx
    rcases hPx with ⟨α, β, θ, ν, hDx⟩
    rw [admitsNMuDWith_iff] at hDx
    rcases hDx with ⟨hα, hβ, hθ, hν, hαθ, hβν, K, hBx⟩
    rw [hasDichotomyBounds_iff] at hBx
    rcases hBx with ⟨_, hK, hfwd, _⟩
    have hPy : AdmitsNMuDProj μ (weightedSystem μ y A) (fun _ ↦ 1) := by
      rw [admitsNMuDProj_iff]
      refine ⟨α, β, θ, ν, admitsNMuDWith_iff.mpr ⟨hα, hβ, hθ, hν, hαθ, hβν, K, ?_⟩⟩
      refine hasDichotomyBounds_one_of_fwd hK (fun k n hnk ↦ ?_) β ν
      rw [fwdEvol_weightedSystem_shift μ x y A hnk, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
      have hrpow : (μ k / μ n) ^ (x - y) ≤ 1 := by
        have hexp_le : x - y ≤ (0 : ℝ) := sub_nonpos.mpr hxy
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk) hexp_le
      have hf1 := hfwd k n hnk
      rw [mul_one] at hf1
      calc (μ k / μ n) ^ (x - y) * ‖fwdEvol (weightedSystem μ x A) k n‖
          ≤ 1 * (K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) :=
            mul_le_mul hrpow hf1 (norm_nonneg _) zero_le_one
        _ = K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ) := one_mul _
    exact ⟨fun _ ↦ 1, hPy, by simp⟩
  obtain ⟨m, hm_le, a, b, hab, hne_iv, hstrict_iv, heq_union⟩ :=
    compl_union_open_ordConnected_eq_closedERealIntervals G hG_open hG_ord hG_strict hG_low hG_up
  rw [hG_union, ← nmuSpectrum_eq_compl] at heq_union
  refine ⟨⟨m, hm_le, a, b, hab, hne_iv, hstrict_iv, heq_union, fun ε hBG ↦ ?_⟩,
    hItem1, hItem2, hItem3⟩
  have hne_spec := nmuSpectrum_nonempty_of_hasNMuBoundedGrowth hBG
  have hbdd_spec := (isBounded_nmuSpectrum_of_hasNMuBoundedGrowth hBG).1
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero hm0
    subst hm_zero
    rw [Set.iUnion_of_empty] at heq_union
    rw [heq_union] at hne_spec
    exact Set.not_nonempty_empty hne_spec
  refine ⟨hm_pos, ?_, ?_⟩
  · intro ha0_bot
    rcases hne_iv ⟨0, hm_pos⟩ with ⟨x₀, _, hx₀_b⟩
    rw [Metric.isBounded_iff] at hbdd_spec
    obtain ⟨C, hC⟩ := hbdd_spec
    have hx_lo : x₀ - |C| - 1 ∈ nmuSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      refine ⟨⟨0, hm_pos⟩, ?_⟩
      rw [mem_closedERealInterval_iff, ha0_bot]
      exact ⟨bot_le, le_trans (EReal.coe_le_coe_iff.mpr (by linarith [abs_nonneg C])) hx₀_b⟩
    have hx₀_mem : x₀ ∈ nmuSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      exact ⟨⟨0, hm_pos⟩, ha0_bot ▸ bot_le, hx₀_b⟩
    have hd := hC hx_lo hx₀_mem
    rw [Real.dist_eq] at hd
    have hdiff : x₀ - |C| - 1 - x₀ = -(|C| + 1) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)] at hd
    linarith [le_abs_self C]
  · intro hbm_top
    let imax : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
    rcases hne_iv imax with ⟨x₀, hx₀_a, _⟩
    rw [Metric.isBounded_iff] at hbdd_spec
    obtain ⟨C, hC⟩ := hbdd_spec
    have hx_hi : x₀ + |C| + 1 ∈ nmuSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      refine ⟨imax, ?_⟩
      rw [mem_closedERealInterval_iff, hbm_top]
      exact ⟨le_trans hx₀_a (EReal.coe_le_coe_iff.mpr (by linarith [abs_nonneg C])), le_top⟩
    have hx₀_mem : x₀ ∈ nmuSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      exact ⟨imax, hx₀_a, hbm_top ▸ le_top⟩
    have hd := hC hx_hi hx₀_mem
    rw [Real.dist_eq, add_sub_right_comm, add_sub_cancel_left,
      abs_of_nonneg (by positivity)] at hd
    linarith [le_abs_self C]

/-- **Spectral Theorem for Uniform `μ`-Dichotomy (`\label{770}`, uniform case)** (`d ≥ 1`):
`Σ_μD(A)` is a union of `m ≤ d` nonempty closed extended-real intervals `[a_i, b_i]` with
`a_i ≤ b_i < a_{i + 1}`, satisfying items `(i)`–`(iv)`. -/
theorem spectral_theorem_muD {d : ℕ} [NeZero d] (μ : DiscreteGrowthRate)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) :
    (∃ (m : ℕ) (_ : m ≤ d) (a b : Fin m → EReal),
      (∀ i : Fin m, a i ≤ b i) ∧
      (∀ i : Fin m, (closedERealInterval (a i) (b i)).Nonempty) ∧
      (∀ i j : Fin m, i < j → b i < a j) ∧
      muSpectrum μ A = ⋃ i : Fin m, closedERealInterval (a i) (b i) ∧
      (HasMuBoundedGrowth μ A →
        ∃ hm : 0 < m, a ⟨0, hm⟩ ≠ ⊥ ∧ b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≠ ⊤)) ∧
    (∀ γ ∈ muResolvent μ A,
      ∃! P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsMuDProj μ (weightedSystem μ γ A) P) ∧
    (∀ γ ∈ muResolvent μ A, ∀ ζ ∈ muResolvent μ A,
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsMuDProj μ (weightedSystem μ γ A) P →
        AdmitsMuDProj μ (weightedSystem μ ζ A) Q →
        (P = Q ↔ connectedComponentIn (muResolvent μ A) γ =
          connectedComponentIn (muResolvent μ A) ζ)) ∧
    (∀ γ ∈ muResolvent μ A, ∀ ζ ∈ muResolvent μ A,
      connectedComponentIn (muResolvent μ A) γ ≠
        connectedComponentIn (muResolvent μ A) ζ → γ < ζ →
      unstableManifold (weightedSystem μ ζ A) ⊂ unstableManifold (weightedSystem μ γ A) ∧
        stableManifold (weightedSystem μ γ A) ⊂ stableManifold (weightedSystem μ ζ A)) := by
  have hItem1 : ∀ γ ∈ muResolvent μ A,
      ∃! P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsMuDProj μ (weightedSystem μ γ A) P := by
    intro γ hγ
    rw [mem_muResolvent_iff, admitsMuD_iff] at hγ
    rcases hγ with ⟨P, hP⟩
    refine ⟨P, hP, fun Q hQ ↦ ?_⟩
    have hUPP := (splitting_and_usp_upp_of_muD hP).2.2.2.2.2
    exact hasUPP_iff.mp hUPP Q P hQ.to_admitsNMuDProj.to_admitsSNMuDProj
      hP.to_admitsNMuDProj.to_admitsSNMuDProj
  have hItem2 : ∀ γ ∈ muResolvent μ A, ∀ ζ ∈ muResolvent μ A,
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsMuDProj μ (weightedSystem μ γ A) P →
        AdmitsMuDProj μ (weightedSystem μ ζ A) Q →
        (P = Q ↔ connectedComponentIn (muResolvent μ A) γ =
          connectedComponentIn (muResolvent μ A) ζ) := by
    intro γ hγ ζ hζ P Q hP hQ
    rw [connectedComponentIn_eq_iff_Icc_subset hγ hζ]
    constructor
    · rintro rfl
      intro η ⟨hmin, hmax⟩
      rw [mem_muResolvent_iff, admitsMuD_iff]
      rcases le_total γ ζ with hle | hge
      · rw [min_eq_left hle] at hmin
        rw [max_eq_right hle] at hmax
        exact ⟨P, (admitsProj_weightedSystem_of_Icc hmin hmax).2.2 hP hQ⟩
      · rw [min_eq_right hge] at hmin
        rw [max_eq_left hge] at hmax
        exact ⟨P, (admitsProj_weightedSystem_of_Icc hmin hmax).2.2 hQ hP⟩
    · intro hsub
      exact (manifolds_eq_of_interval_subset_muResolvent Set.ordConnected_Icc hsub
        ⟨min_le_left γ ζ, le_max_left γ ζ⟩ ⟨min_le_right γ ζ, le_max_right γ ζ⟩).2.2 P Q hP hQ
  have hItem3 : ∀ γ ∈ muResolvent μ A, ∀ ζ ∈ muResolvent μ A,
      connectedComponentIn (muResolvent μ A) γ ≠
        connectedComponentIn (muResolvent μ A) ζ → γ < ζ →
      unstableManifold (weightedSystem μ ζ A) ⊂ unstableManifold (weightedSystem μ γ A) ∧
        stableManifold (weightedSystem μ γ A) ⊂ stableManifold (weightedSystem μ ζ A) := by
    intro γ hγ ζ hζ hgap_ne hlt
    rcases admitsMuD_iff.mp (mem_muResolvent_iff.mp hγ) with ⟨Pγ, hPγ⟩
    rcases admitsMuD_iff.mp (mem_muResolvent_iff.mp hζ) with ⟨Pζ, hPζ⟩
    have hPQ_ne : Pγ ≠ Pζ := fun heq ↦ hgap_ne ((hItem2 γ hγ ζ hζ Pγ Pζ hPγ hPζ).mp heq)
    have htfae := mu_manifold_inter_spectrum_rank_tfae hlt hPγ hPζ
    have hrk_S : Module.finrank ℝ (stableSubmodule (weightedSystem μ γ A) 0) <
        Module.finrank ℝ (stableSubmodule (weightedSystem μ ζ A) 0) :=
      (htfae.out 5 3).mp hPQ_ne
    have hrk_U : Module.finrank ℝ (unstableSubmodule (weightedSystem μ ζ A) 0) <
        Module.finrank ℝ (unstableSubmodule (weightedSystem μ γ A) 0) :=
      (htfae.out 5 4).mp hPQ_ne
    refine ⟨Set.ssubset_iff_subset_ne.mpr ⟨unstableManifold_weightedSystem_anti hlt.le, ?_⟩,
      Set.ssubset_iff_subset_ne.mpr ⟨stableManifold_weightedSystem_mono hlt.le, ?_⟩⟩
    · intro heq_U
      have hsub_eq : unstableSubmodule (weightedSystem μ ζ A) 0 =
          unstableSubmodule (weightedSystem μ γ A) 0 := by
        ext v
        rw [mem_unstableSubmodule_iff, mem_unstableSubmodule_iff]
        exact Set.ext_iff.mp heq_U (0, v)
      rw [hsub_eq] at hrk_U; exact lt_irrefl _ hrk_U
    · intro heq_S
      have hsub_eq : stableSubmodule (weightedSystem μ γ A) 0 =
          stableSubmodule (weightedSystem μ ζ A) 0 := by
        ext v
        rw [mem_stableSubmodule_iff, mem_stableSubmodule_iff]
        exact Set.ext_iff.mp heq_S (0, v)
      rw [hsub_eq] at hrk_S; exact lt_irrefl _ hrk_S
  let G : Fin (d + 1) → Set ℝ := fun r ↦
    {γ : ℝ | ∃ P : ℤ → Matrix (Fin d) (Fin d) ℝ,
      AdmitsMuDProj μ (weightedSystem μ γ A) P ∧ (P 0).rank = r.1}
  have hG_union : (⋃ r : Fin (d + 1), G r) = muResolvent μ A := by
    ext γ
    simp only [Set.mem_iUnion, G, mem_muResolvent_iff, admitsMuD_iff]
    constructor
    · rintro ⟨_, P, hP, _⟩; exact ⟨P, hP⟩
    · rintro ⟨P, hP⟩
      have hrk : (P 0).rank ≤ d := by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
        simpa [finrank_euclideanSpace_fin] using
          Submodule.finrank_le (LinearMap.range (Matrix.toEuclideanLin (P 0)))
      exact ⟨⟨(P 0).rank, Nat.lt_succ_of_le hrk⟩, P, hP, rfl⟩
  have hG_open : ∀ r : Fin (d + 1), IsOpen (G r) := by
    intro r
    rw [isOpen_iff_forall_mem_open]
    rintro γ ⟨P, hP, hrk⟩
    obtain ⟨ε, hε, hnhd⟩ := exists_nhds_admitsMuDProj_weightedSystem hP
    exact ⟨Set.Ioo (γ - ε) (γ + ε), fun ζ hζ ↦ ⟨P, hnhd ζ hζ, hrk⟩,
      isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  have hG_ord : ∀ r : Fin (d + 1), (G r).OrdConnected := by
    intro r
    rw [Set.ordConnected_iff]
    rintro γ ⟨Pγ, hPγ, hrγ⟩ ζ ⟨Pζ, hPζ, hrζ⟩ hle η ⟨hγη, hηζ⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have : η = γ := by linarith
      subst this; exact ⟨Pγ, hPγ, hrγ⟩
    · have hPQ : Pγ = Pζ := by
        by_contra hne
        have hlt_rk := ((mu_manifold_inter_spectrum_rank_tfae hlt hPγ hPζ).out 5 3).mp hne
        have hsp_γ := splitting_and_usp_upp_of_muD hPγ
        have hsp_ζ := splitting_and_usp_upp_of_muD hPζ
        have h1 : Module.finrank ℝ (stableSubmodule (weightedSystem μ γ A) 0) = (Pγ 0).rank := by
          have hs : stableSubmodule (weightedSystem μ γ A) 0 =
              LinearMap.range (Matrix.toEuclideanLin (Pγ 0)) := by
            ext v
            rw [mem_stableSubmodule_iff, ← hsp_γ.1, mem_projectorImageManifold_iff]
          rw [hs, Matrix.rank_eq_finrank_range_toEuclideanLin]
        have h2 : Module.finrank ℝ (stableSubmodule (weightedSystem μ ζ A) 0) = (Pζ 0).rank := by
          have hs : stableSubmodule (weightedSystem μ ζ A) 0 =
              LinearMap.range (Matrix.toEuclideanLin (Pζ 0)) := by
            ext v
            rw [mem_stableSubmodule_iff, ← hsp_ζ.1, mem_projectorImageManifold_iff]
          rw [hs, Matrix.rank_eq_finrank_range_toEuclideanLin]
        omega
      subst hPQ
      exact ⟨Pγ, (admitsProj_weightedSystem_of_Icc hγη hηζ).2.2 hPγ hPζ, hrγ⟩
  have hG_strict : ∀ r₁ r₂ : Fin (d + 1), r₁ < r₂ → ∀ x ∈ G r₁, ∀ y ∈ G r₂, x < y := by
    rintro r₁ r₂ hrlt x ⟨Px, hPx, hrx⟩ y ⟨Py, hPy, hry⟩
    by_contra! hyx
    rcases eq_or_lt_of_le hyx with heq_yx | hlt_yx
    · subst heq_yx
      have hPQ := (hItem1 y (mem_muResolvent_iff.mpr (admitsMuD_iff.mpr ⟨Px, hPx⟩))).unique hPx hPy
      subst hPQ; rw [hrx] at hry
      exact (Fin.ne_of_lt hrlt) (Fin.ext hry)
    · have hsub_le : stableSubmodule (weightedSystem μ y A) 0 ≤
          stableSubmodule (weightedSystem μ x A) 0 := by
        intro v hv
        rw [mem_stableSubmodule_iff] at hv ⊢
        exact stableManifold_weightedSystem_mono hlt_yx.le hv
      have hfin_le := Submodule.finrank_mono hsub_le
      have hsp_x := splitting_and_usp_upp_of_muD hPx
      have hsp_y := splitting_and_usp_upp_of_muD hPy
      have h1 : Module.finrank ℝ (stableSubmodule (weightedSystem μ x A) 0) = (Px 0).rank := by
        have hs : stableSubmodule (weightedSystem μ x A) 0 =
            LinearMap.range (Matrix.toEuclideanLin (Px 0)) := by
          ext v
          rw [mem_stableSubmodule_iff, ← hsp_x.1, mem_projectorImageManifold_iff]
        rw [hs, Matrix.rank_eq_finrank_range_toEuclideanLin]
      have h2 : Module.finrank ℝ (stableSubmodule (weightedSystem μ y A) 0) = (Py 0).rank := by
        have hs : stableSubmodule (weightedSystem μ y A) 0 =
            LinearMap.range (Matrix.toEuclideanLin (Py 0)) := by
          ext v
          rw [mem_stableSubmodule_iff, ← hsp_y.1, mem_projectorImageManifold_iff]
        rw [hs, Matrix.rank_eq_finrank_range_toEuclideanLin]
      rw [h1, h2, hrx, hry] at hfin_le
      exact not_lt_of_ge hfin_le (Fin.lt_def.mp hrlt)
  have hG_low : IsLowerSet (G 0) := by
    rintro x y hyx ⟨Px, hPx, hrx⟩
    have hPx_eq : Px = (fun _ ↦ 0) := by
      ext n : 1
      have hrn : (Px n).rank = 0 := by
        rw [hPx.to_admitsNMuDProj.to_admitsSNMuDProj.isInvariantProjector.rank_eq n 0, hrx]; rfl
      exact (eq_zero_or_eq_one_of_idem_rank
        (hPx.to_admitsNMuDProj.to_admitsSNMuDProj.isInvariantProjector.idem n)).1 hrn
    subst hPx_eq
    rw [admitsMuDProj_iff] at hPx
    rcases hPx with ⟨α, β, hDx⟩
    rw [admitsMuDWith_iff] at hDx
    rcases hDx with ⟨hα, hβ, K, hBx⟩
    rw [hasDichotomyBounds_iff] at hBx
    rcases hBx with ⟨hP0_x, hK, _, hbwd⟩
    have hP0_A : IsInvariantProjector A (fun _ ↦ 0) :=
      isInvariantProjector_weightedSystem_iff.mp hP0_x
    have hPy : AdmitsMuDProj μ (weightedSystem μ y A) (fun _ ↦ 0) := by
      rw [admitsMuDProj_iff]
      refine ⟨α, β, admitsMuDWith_iff.mpr ⟨hα, hβ, K, ?_⟩⟩
      rw [hasDichotomyBounds_iff]
      refine ⟨isInvariantProjector_weightedSystem_iff.mpr hP0_A, hK, fun k n _ ↦ ?_,
        fun k n hkn ↦ ?_⟩
      · simp only [mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) _))
          (Real.rpow_nonneg (μ.nonneg n) _)
      · rw [bwdComplEvol_weightedSystem_shift μ x y hP0_A hkn, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
        have hrpow : (μ k / μ n) ^ (x - y) ≤ 1 := by
          have hexp_ge : (0 : ℝ) ≤ x - y := sub_nonneg.mpr hyx
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n) (μ.div_le_one_of_ge hkn) hexp_ge
        calc (μ k / μ n) ^ (x - y) * ‖bwdComplEvol (weightedSystem μ x A) (fun _ ↦ 0) k n‖
            ≤ 1 * (K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * 0)) :=
              mul_le_mul hrpow (hbwd k n hkn) (norm_nonneg _) zero_le_one
          _ = K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * 0) := one_mul _
    exact ⟨fun _ ↦ 0, hPy, Matrix.rank_zero⟩
  have hG_up : IsUpperSet (G (Fin.last d)) := by
    rintro x y hxy ⟨Px, hPx, hrx⟩
    have hPx_eq : Px = (fun _ ↦ 1) := by
      ext n : 1
      have hrn : (Px n).rank = d := by
        rw [hPx.to_admitsNMuDProj.to_admitsSNMuDProj.isInvariantProjector.rank_eq n 0, hrx]; rfl
      exact (eq_zero_or_eq_one_of_idem_rank
        (hPx.to_admitsNMuDProj.to_admitsSNMuDProj.isInvariantProjector.idem n)).2 hrn
    subst hPx_eq
    rw [admitsMuDProj_iff] at hPx
    rcases hPx with ⟨α, β, hDx⟩
    rw [admitsMuDWith_iff] at hDx
    rcases hDx with ⟨hα, hβ, K, hBx⟩
    rw [hasDichotomyBounds_iff] at hBx
    rcases hBx with ⟨_, hK, hfwd, _⟩
    have hPy : AdmitsMuDProj μ (weightedSystem μ y A) (fun _ ↦ 1) := by
      rw [admitsMuDProj_iff]
      refine ⟨α, β, admitsMuDWith_iff.mpr ⟨hα, hβ, K, ?_⟩⟩
      refine hasDichotomyBounds_one_of_fwd hK (fun k n hnk ↦ ?_) β 0
      rw [fwdEvol_weightedSystem_shift μ x y A hnk, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
      have hrpow : (μ k / μ n) ^ (x - y) ≤ 1 := by
        have hexp_le : x - y ≤ (0 : ℝ) := sub_nonpos.mpr hxy
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk) hexp_le
      have hf1 := hfwd k n hnk
      rw [mul_one] at hf1
      calc (μ k / μ n) ^ (x - y) * ‖fwdEvol (weightedSystem μ x A) k n‖
          ≤ 1 * (K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * 0)) :=
            mul_le_mul hrpow hf1 (norm_nonneg _) zero_le_one
        _ = K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * 0) := one_mul _
    exact ⟨fun _ ↦ 1, hPy, by simp⟩
  obtain ⟨m, hm_le, a, b, hab, hne_iv, hstrict_iv, heq_union⟩ :=
    compl_union_open_ordConnected_eq_closedERealIntervals G hG_open hG_ord hG_strict hG_low hG_up
  rw [hG_union, ← muSpectrum_eq_compl] at heq_union
  refine ⟨⟨m, hm_le, a, b, hab, hne_iv, hstrict_iv, heq_union, fun hBG ↦ ?_⟩,
    hItem1, hItem2, hItem3⟩
  have hne_spec := muSpectrum_nonempty_of_hasMuBoundedGrowth hBG
  have hbdd_spec := isBounded_muSpectrum_of_hasMuBoundedGrowth hBG
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero hm0
    subst hm_zero
    rw [Set.iUnion_of_empty] at heq_union
    rw [heq_union] at hne_spec
    exact Set.not_nonempty_empty hne_spec
  refine ⟨hm_pos, ?_, ?_⟩
  · intro ha0_bot
    rcases hne_iv ⟨0, hm_pos⟩ with ⟨x₀, _, hx₀_b⟩
    rw [Metric.isBounded_iff] at hbdd_spec
    obtain ⟨C, hC⟩ := hbdd_spec
    have hx_lo : x₀ - |C| - 1 ∈ muSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      refine ⟨⟨0, hm_pos⟩, ?_⟩
      rw [mem_closedERealInterval_iff, ha0_bot]
      exact ⟨bot_le, le_trans (EReal.coe_le_coe_iff.mpr (by linarith [abs_nonneg C])) hx₀_b⟩
    have hx₀_mem : x₀ ∈ muSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      exact ⟨⟨0, hm_pos⟩, ha0_bot ▸ bot_le, hx₀_b⟩
    have hd := hC hx_lo hx₀_mem
    rw [Real.dist_eq] at hd
    have hdiff : x₀ - |C| - 1 - x₀ = -(|C| + 1) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)] at hd
    linarith [le_abs_self C]
  · intro hbm_top
    let imax : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
    rcases hne_iv imax with ⟨x₀, hx₀_a, _⟩
    rw [Metric.isBounded_iff] at hbdd_spec
    obtain ⟨C, hC⟩ := hbdd_spec
    have hx_hi : x₀ + |C| + 1 ∈ muSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      refine ⟨imax, ?_⟩
      rw [mem_closedERealInterval_iff, hbm_top]
      exact ⟨le_trans hx₀_a (EReal.coe_le_coe_iff.mpr (by linarith [abs_nonneg C])), le_top⟩
    have hx₀_mem : x₀ ∈ muSpectrum μ A := by
      rw [heq_union, Set.mem_iUnion]
      exact ⟨imax, hx₀_a, hbm_top ▸ le_top⟩
    have hd := hC hx_hi hx₀_mem
    rw [Real.dist_eq, add_sub_right_comm, add_sub_cancel_left,
      abs_of_nonneg (by positivity)] at hd
    linarith [le_abs_self C]

end Papers.arxiv_2501_04676
