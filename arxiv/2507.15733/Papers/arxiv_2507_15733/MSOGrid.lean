module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.FinTPDS

/-!
# Example `E-MSO` Loop-Connected tPDS and Positive-Quadrant Grid Isomorphism

This module defines Kuske's 1-state, 2-letter saturated loop-connected tPDS `msoTPDS`
(`main.tex`, Example `E-MSO`, lines 599–614), proves its exact
reachability characterization for all exponents, exhibits the `k = 0` boundary-slip counterexample
`example_MSO_zero_boundary_counterexample`, and establishes the positive-quadrant grid isomorphism
`(ℕ × ℕ, ≤)` together with first-order definitions of horizontal (`msoTPDS_right_iff`) and
vertical (`msoTPDS_up_iff`) adjacency.
-/

public section

namespace Papers.arxiv_2507_15733

/-! ### Kuske's 1-State 2-Letter Loop-Connected tPDS (`main.tex` lines 599–608) -/

/-- Kuske's Example `E-MSO` pushdown system: `Q = {0}`, `Σ = {a=0, b=1}`, `(a, b) ∈ I`
(`depEdges = []`), transitions `(0, 0, [0, 0], 0)` and `(0, 1, [1, 1], 0)`. -/
@[expose] def msoTPDS : FinTPDS where
  numStates := 1
  numAlpha := 2
  depEdges := []
  trans := [(0, 0, [0, 0], 0), (0, 1, [1, 1], 0)]

/-- Unique control state of `msoTPDS`. -/
@[expose] def msoQ : Fin msoTPDS.numStates := ⟨0, by decide⟩

/-- First pushdown letter `a` of `msoTPDS`. -/
@[expose] def msoA : Fin msoTPDS.numAlpha := ⟨0, by decide⟩

/-- Second pushdown letter `b` of `msoTPDS`. -/
@[expose] def msoB : Fin msoTPDS.numAlpha := ⟨1, by decide⟩

/-- `msoTPDS` has one control state. -/
theorem msoTPDS_numStates : msoTPDS.numStates = 1 := rfl

/-- `msoTPDS` has two pushdown letters. -/
theorem msoTPDS_numAlpha : msoTPDS.numAlpha = 2 := rfl

/-- `msoQ` has underlying index `0`. -/
theorem msoQ_val : msoQ.val = 0 := rfl

/-- Every control state of `msoTPDS` equals `msoQ`. -/
theorem eq_msoQ (q : Fin msoTPDS.numStates) : q = msoQ :=
  Fin.ext (by have := q.isLt; change q.val < 1 at this; change q.val = 0; omega)

private theorem msoDep_rel_iff (x y : Fin msoTPDS.numAlpha) :
    msoTPDS.toDependenceAlphabet.rel x y ↔ x = y := by
  change msoTPDS.depBool x.val y.val = true ↔ x = y
  have hall : ∀ a b : Fin 2,
      ((a.val == b.val) || ([] : List (ℕ × ℕ)).contains (a.val, b.val) ||
        ([] : List (ℕ × ℕ)).contains (b.val, a.val)) = true ↔ a.val = b.val := by
    decide
  rw [Fin.ext_iff]
  exact hall ⟨x.val, x.isLt⟩ ⟨y.val, y.isLt⟩

private theorem mem_transitions_msoTPDS {p q : Fin msoTPDS.numStates} {a : Fin msoTPDS.numAlpha}
    {w : List (Fin msoTPDS.numAlpha)} :
    (p, a, w, q) ∈ msoTPDS.toPushdownSystem.transitions ↔ w = [a, a] := by
  rw [FinTPDS.mem_transitions_toPushdownSystem]
  simp only [msoTPDS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  have hp : p.val = 0 := by have := p.isLt; change p.val < 1 at this; omega
  have hq : q.val = 0 := by have := q.isLt; change q.val < 1 at this; omega
  have hmap : ∀ u v : List (Fin msoTPDS.numAlpha), u.map Fin.val = v.map Fin.val ↔ u = v :=
    fun u v => ⟨fun h => List.map_injective_iff.mpr Fin.val_injective h, fun h => congrArg _ h⟩
  have ha_cases : a = msoA ∨ a = msoB := by
    have := a.isLt; change a.val < 2 at this
    by_cases h0 : a.val = 0
    · exact Or.inl (Fin.ext (by simp [msoA, h0]))
    · exact Or.inr (Fin.ext (by simp [msoB]; omega))
  rcases ha_cases with rfl | rfl
  · simp only [hp, hq, true_and, and_true, msoA, zero_ne_one, false_and, or_false]
    exact hmap w [msoA, msoA]
  · simp only [hp, hq, true_and, and_true, msoB, one_ne_zero, false_and, false_or]
    exact hmap w [msoB, msoB]

/-- `msoTPDS` is a valid trace-pushdown system (`main.tex` lines 602–603). -/
theorem isTPDS_msoTPDS : msoTPDS.toPushdownSystem.IsTPDS where
  dep_subset := by
    intro p a w q htr c hc
    rw [mem_transitions_msoTPDS.mp htr] at hc
    obtain ⟨b, hb, hbc⟩ := (DependenceAlphabet.mem_depWord _).mp hc
    have hba : b = a := by simpa using hb
    exact (DependenceAlphabet.mem_depOf _).mpr (hba ▸ hbc)
  commute := by
    intro p a v q b w r h1 h2 _
    refine ⟨msoQ, ?_, ?_⟩
    · exact mem_transitions_msoTPDS.mpr (mem_transitions_msoTPDS.mp h2)
    · exact mem_transitions_msoTPDS.mpr (mem_transitions_msoTPDS.mp h1)

/-- `msoTPDS` is saturated because no transition writes `ε` (`main.tex` lines 603–604). -/
theorem isSaturated_msoTPDS : msoTPDS.toPushdownSystem.IsSaturated := by
  rw [PushdownSystem.isSaturated_iff]
  intro p q r a b u v _ h2 _
  have hw := mem_transitions_msoTPDS.mp h2
  simp at hw

/-- `msoTPDS` is a loop-connected tPDS (`main.tex` lines 604–607). -/
theorem isLoopConnected_msoTPDS : msoTPDS.IsLoopConnectedTPDS := by
  rw [FinTPDS.isLoopConnectedTPDS_iff, PushdownSystem.isLoopConnected_iff]
  refine ⟨isTPDS_msoTPDS, isSaturated_msoTPDS, fun n p a u v _ _ hsteps => ?_⟩
  cases n with
  | zero =>
    simp only [List.ofFn_zero, List.flatten_nil]
    have hemp : DependenceAlphabet.wordAlph ([] : List (Fin msoTPDS.numAlpha)) = ∅ := by
      ext x; simp [DependenceAlphabet.mem_wordAlph]
    change msoTPDS.toDependenceAlphabet.IsConnected (DependenceAlphabet.wordAlph [])
    rw [hemp]
    exact DependenceAlphabet.isConnected_empty _
  | succ m =>
    have ha_step : ∀ i : Fin (m + 1),
        a i.succ = a i.castSucc ∧ ∀ c ∈ u i, c = a i.castSucc := by
      intro i
      have hw := mem_transitions_msoTPDS.mp (hsteps i).1
      have hsub : ∀ x ∈ u i ++ a i.succ :: v i, x = a i.castSucc := by
        intro x hx
        rw [hw] at hx
        simpa using hx
      exact ⟨hsub (a i.succ) (by simp), fun c hc => hsub c (by simp [hc])⟩
    have ha_const : ∀ j : Fin (m + 2), a j = a 0 := by
      intro ⟨j, hj⟩
      induction j with
      | zero => rfl
      | succ k ih =>
        have hk : k < m + 1 := by omega
        have hstep := (ha_step ⟨k, hk⟩).1
        exact hstep.trans (ih (by omega))
    have hsub0 : DependenceAlphabet.wordAlph (List.ofFn u).flatten ⊆ {a 0} := by
      intro x hx
      rw [DependenceAlphabet.mem_wordAlph, List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      rw [List.mem_ofFn] at hl
      obtain ⟨i, rfl⟩ := hl
      have hxa := (ha_step i).2 x hxl
      exact Set.mem_singleton_iff.mpr (hxa.trans (ha_const i.castSucc))
    change msoTPDS.toDependenceAlphabet.IsConnected
      (DependenceAlphabet.wordAlph (List.ofFn u).flatten)
    rw [DependenceAlphabet.isConnected_iff_reflTransGen]
    intro x hx y hy
    have hx0 : x = a 0 := Set.mem_singleton_iff.mp (hsub0 hx)
    have hy0 : y = a 0 := Set.mem_singleton_iff.mp (hsub0 hy)
    rw [hx0, hy0]

/-! ### Exact Reachability Characterization and Positive-Quadrant Grid Isomorphism -/

/-- Canonical trace `[a^k b^ℓ]` in `msoTPDS`. -/
@[expose] def msoTrace (k ℓ : ℕ) : msoTPDS.toPushdownSystem.D.TraceMonoid :=
  msoTPDS.toPushdownSystem.D.toTrace (List.replicate k msoA ++ List.replicate ℓ msoB)

private theorem filter_replicate_pair (k ℓ : ℕ) :
    (List.replicate k msoA ++ List.replicate ℓ msoB).filter
        (fun c : Fin msoTPDS.numAlpha => decide (c = msoA ∨ c = msoA)) = List.replicate k msoA ∧
    (List.replicate k msoA ++ List.replicate ℓ msoB).filter
        (fun c : Fin msoTPDS.numAlpha => decide (c = msoB ∨ c = msoB)) = List.replicate ℓ msoB := by
  constructor
  · rw [List.filter_append]
    have h1 : (List.replicate k msoA).filter (fun c => decide (c = msoA ∨ c = msoA)) =
        List.replicate k msoA := by
      rw [List.filter_eq_self]; intro c hc; rw [(List.mem_replicate.mp hc).2]; decide
    have h2 : (List.replicate ℓ msoB).filter (fun c => decide (c = msoA ∨ c = msoA)) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; rw [(List.mem_replicate.mp hc).2]; decide
    rw [h1, h2, List.append_nil]
  · rw [List.filter_append]
    have h1 : (List.replicate k msoA).filter (fun c => decide (c = msoB ∨ c = msoB)) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; rw [(List.mem_replicate.mp hc).2]; decide
    have h2 : (List.replicate ℓ msoB).filter (fun c => decide (c = msoB ∨ c = msoB)) =
        List.replicate ℓ msoB := by
      rw [List.filter_eq_self]; intro c hc; rw [(List.mem_replicate.mp hc).2]; decide
    rw [h1, h2, List.nil_append]

theorem msoTrace_injective {k₁ ℓ₁ k₂ ℓ₂ : ℕ} (h : msoTrace k₁ ℓ₁ = msoTrace k₂ ℓ₂) :
    k₁ = k₂ ∧ ℓ₁ = ℓ₂ := by
  rw [msoTrace, msoTrace, DependenceAlphabet.toTrace_eq_iff_filter_pair_eq] at h
  have h0 := h msoA msoA ((msoDep_rel_iff msoA msoA).mpr rfl)
  have h1 := h msoB msoB ((msoDep_rel_iff msoB msoB).mpr rfl)
  rw [(filter_replicate_pair k₁ ℓ₁).1, (filter_replicate_pair k₂ ℓ₂).1] at h0
  rw [(filter_replicate_pair k₁ ℓ₁).2, (filter_replicate_pair k₂ ℓ₂).2] at h1
  have hk := congrArg List.length h0
  have hℓ := congrArg List.length h1
  simp only [List.length_replicate] at hk hℓ
  exact ⟨hk, hℓ⟩

theorem msoTrace_surjective (t : msoTPDS.toPushdownSystem.D.TraceMonoid) :
    ∃ k ℓ : ℕ, t = msoTrace k ℓ := by
  obtain ⟨w, rfl⟩ := msoTPDS.toPushdownSystem.D.exists_toTrace t
  refine ⟨w.count msoA, w.count msoB, ?_⟩
  rw [msoTrace, DependenceAlphabet.toTrace_eq_iff_filter_pair_eq]
  intro a b hab
  have hba : a = b := (msoDep_rel_iff a b).mp hab
  subst hba
  have hfilt : ∀ x : Fin msoTPDS.numAlpha, w.filter (fun c => decide (c = x ∨ c = x)) =
      List.replicate (w.count x) x := by
    intro x
    induction w with
    | nil => simp
    | cons c ws ih =>
      simp only [or_self] at ih ⊢
      by_cases hcx : c = x
      · subst hcx
        simp [List.count_cons_self, List.replicate_succ, ih]
      · simp [hcx, ih]
  have ha_cases : a = msoA ∨ a = msoB := by
    have := a.isLt; change a.val < 2 at this
    by_cases h0 : a.val = 0
    · exact Or.inl (Fin.ext (by simp [msoA, h0]))
    · exact Or.inr (Fin.ext (by simp [msoB]; omega))
  rcases ha_cases with rfl | rfl
  · rw [hfilt msoA, (filter_replicate_pair _ _).1]
  · rw [hfilt msoB, (filter_replicate_pair _ _).2]

theorem msoTrace_mul (k₁ ℓ₁ k₂ ℓ₂ : ℕ) :
    msoTrace k₁ ℓ₁ * msoTrace k₂ ℓ₂ = msoTrace (k₁ + k₂) (ℓ₁ + ℓ₂) := by
  simp only [msoTrace, ← DependenceAlphabet.toTrace_append]
  rw [DependenceAlphabet.toTrace_eq_iff_filter_pair_eq]
  intro a b hab
  have hba : a = b := (msoDep_rel_iff a b).mp hab
  subst hba
  have ha_cases : a = msoA ∨ a = msoB := by
    have := a.isLt; change a.val < 2 at this
    by_cases h0 : a.val = 0
    · exact Or.inl (Fin.ext (by simp [msoA, h0]))
    · exact Or.inr (Fin.ext (by simp [msoB]; omega))
  rcases ha_cases with rfl | rfl
  · rw [List.filter_append, (filter_replicate_pair k₁ ℓ₁).1, (filter_replicate_pair k₂ ℓ₂).1,
      (filter_replicate_pair (k₁ + k₂) (ℓ₁ + ℓ₂)).1, List.replicate_add]
  · rw [List.filter_append, (filter_replicate_pair k₁ ℓ₁).2, (filter_replicate_pair k₂ ℓ₂).2,
      (filter_replicate_pair (k₁ + k₂) (ℓ₁ + ℓ₂)).2, List.replicate_add]

theorem msoTPDS_step_iff (k ℓ m n : ℕ) :
    msoTPDS.toPushdownSystem.Step (msoQ, msoTrace k ℓ) (msoQ, msoTrace m n) ↔
      (0 < k ∧ m = k + 1 ∧ n = ℓ) ∨ (0 < ℓ ∧ m = k ∧ n = ℓ + 1) := by
  rw [PushdownSystem.step_iff]
  constructor
  · rintro ⟨a, w, htr, x, hx1, hx2⟩
    have hw := mem_transitions_msoTPDS.mp htr
    subst hw
    obtain ⟨k', ℓ', rfl⟩ := msoTrace_surjective x
    have ha_cases : a = msoA ∨ a = msoB := by
      have := a.isLt; change a.val < 2 at this
      by_cases h0 : a.val = 0
      · exact Or.inl (Fin.ext (by simp [msoA, h0]))
      · exact Or.inr (Fin.ext (by simp [msoB]; omega))
    rcases ha_cases with rfl | rfl
    · have ha1 : msoTPDS.toPushdownSystem.D.toTrace [msoA] = msoTrace 1 0 := by simp [msoTrace]
      have ha2 : msoTPDS.toPushdownSystem.D.toTrace [msoA, msoA] = msoTrace 2 0 := by
        simp [msoTrace]
      rw [ha1, msoTrace_mul] at hx1
      rw [ha2, msoTrace_mul] at hx2
      obtain ⟨hk, hℓ⟩ := msoTrace_injective hx1
      obtain ⟨hm, hn⟩ := msoTrace_injective hx2
      exact Or.inl ⟨by omega, by omega, by omega⟩
    · have hb1 : msoTPDS.toPushdownSystem.D.toTrace [msoB] = msoTrace 0 1 := by simp [msoTrace]
      have hb2 : msoTPDS.toPushdownSystem.D.toTrace [msoB, msoB] = msoTrace 0 2 := by
        simp [msoTrace]
      rw [hb1, msoTrace_mul] at hx1
      rw [hb2, msoTrace_mul] at hx2
      obtain ⟨hk, hℓ⟩ := msoTrace_injective hx1
      obtain ⟨hm, hn⟩ := msoTrace_injective hx2
      exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (⟨hk, hm, hn⟩ | ⟨hℓ, hm, hn⟩)
    · rw [hm, hn]
      refine ⟨msoA, [msoA, msoA], mem_transitions_msoTPDS.mpr rfl, msoTrace (k - 1) ℓ, ?_, ?_⟩
      · have ha1 : msoTPDS.toPushdownSystem.D.toTrace [msoA] = msoTrace 1 0 := by simp [msoTrace]
        rw [ha1, msoTrace_mul]
        congr 1; omega
      · have ha2 : msoTPDS.toPushdownSystem.D.toTrace [msoA, msoA] = msoTrace 2 0 := by
          simp [msoTrace]
        rw [ha2, msoTrace_mul]
        congr 1; omega
    · rw [hm, hn]
      refine ⟨msoB, [msoB, msoB], mem_transitions_msoTPDS.mpr rfl, msoTrace k (ℓ - 1), ?_, ?_⟩
      · have hb1 : msoTPDS.toPushdownSystem.D.toTrace [msoB] = msoTrace 0 1 := by simp [msoTrace]
        rw [hb1, msoTrace_mul]
        congr 1; omega
      · have hb2 : msoTPDS.toPushdownSystem.D.toTrace [msoB, msoB] = msoTrace 0 2 := by
          simp [msoTrace]
        rw [hb2, msoTrace_mul]
        congr 1; omega

/-- Exact reachability characterization of `msoTPDS` for all exponents `k, ℓ, m, n : ℕ`:
zero exponents cannot be incremented, whereas positive exponents can be incremented arbitrarily. -/
theorem msoTPDS_reach_iff (k ℓ m n : ℕ) :
    msoTPDS.toPushdownSystem.Reach (msoQ, msoTrace k ℓ) (msoQ, msoTrace m n) ↔
      (k = m ∨ (0 < k ∧ k ≤ m)) ∧ (ℓ = n ∨ (0 < ℓ ∧ ℓ ≤ n)) := by
  constructor
  · intro h
    refine msoTPDS.toPushdownSystem.reach_ind
      (motive := fun c => ∀ m n, c = (msoQ, msoTrace m n) →
        (k = m ∨ (0 < k ∧ k ≤ m)) ∧ (ℓ = n ∨ (0 < ℓ ∧ ℓ ≤ n)))
      ?_ ?_ h m n rfl
    · intro m' n' h12
      obtain ⟨rfl, rfl⟩ := msoTrace_injective (congrArg Prod.snd h12)
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · intro c₂ c₃ _ hstep ih m' n' h3
      obtain ⟨p₂, t₂⟩ := c₂
      have hp₂ : p₂ = msoQ :=
        Fin.ext (by simp [msoQ]; have := p₂.isLt; change p₂.val < 1 at this; omega)
      subst hp₂
      obtain ⟨k₂, ℓ₂, rfl⟩ := msoTrace_surjective t₂
      obtain ⟨hk2, hℓ2⟩ := ih k₂ ℓ₂ rfl
      rw [h3] at hstep
      rcases (msoTPDS_step_iff k₂ ℓ₂ m' n').mp hstep with
        ⟨hk2_pos, rfl, rfl⟩ | ⟨hℓ2_pos, rfl, rfl⟩
      · refine ⟨Or.inr ?_, hℓ2⟩
        rcases hk2 with rfl | ⟨hk_pos, hle⟩ <;> omega
      · refine ⟨hk2, Or.inr ?_⟩
        rcases hℓ2 with rfl | ⟨hℓ_pos, hle⟩ <;> omega
  · rintro ⟨hk, hℓ⟩
    have hstepA : ∀ d, 0 < k →
        msoTPDS.toPushdownSystem.Reach (msoQ, msoTrace k ℓ) (msoQ, msoTrace (k + d) ℓ) := by
      intro d hkpos
      induction d with
      | zero => exact msoTPDS.toPushdownSystem.reach_refl _
      | succ d ih =>
        exact msoTPDS.toPushdownSystem.reach_trans ih
          (msoTPDS.toPushdownSystem.reach_single
            ((msoTPDS_step_iff (k + d) ℓ (k + d + 1) ℓ).mpr (Or.inl ⟨by omega, rfl, rfl⟩)))
    have hstepB : ∀ d, 0 < ℓ →
        msoTPDS.toPushdownSystem.Reach (msoQ, msoTrace m ℓ) (msoQ, msoTrace m (ℓ + d)) := by
      intro d hℓpos
      induction d with
      | zero => exact msoTPDS.toPushdownSystem.reach_refl _
      | succ d ih =>
        exact msoTPDS.toPushdownSystem.reach_trans ih
          (msoTPDS.toPushdownSystem.reach_single
            ((msoTPDS_step_iff m (ℓ + d) m (ℓ + d + 1)).mpr (Or.inr ⟨by omega, rfl, rfl⟩)))
    have h1 : msoTPDS.toPushdownSystem.Reach (msoQ, msoTrace k ℓ) (msoQ, msoTrace m ℓ) := by
      rcases hk with rfl | ⟨hkpos, hle⟩
      · exact msoTPDS.toPushdownSystem.reach_refl _
      · have h := hstepA (m - k) hkpos
        rwa [Nat.add_sub_cancel' hle] at h
    have h2 : msoTPDS.toPushdownSystem.Reach (msoQ, msoTrace m ℓ) (msoQ, msoTrace m n) := by
      rcases hℓ with rfl | ⟨hℓpos, hle⟩
      · exact msoTPDS.toPushdownSystem.reach_refl _
      · have h := hstepB (n - ℓ) hℓpos
        rwa [Nat.add_sub_cancel' hle] at h
    exact msoTPDS.toPushdownSystem.reach_trans h1 h2

/-- **Boundary-slip counterexample witness (`main.tex` lines 609–610)**: for `k = ℓ = n = 0` and
`m = 1`, we have `k ≤ m ∧ ℓ ≤ n`, yet `(0, [a^0 b^0]) ⊢* (0, [a^1 b^0])` does *not* hold because
the empty stack admits no transitions. -/
theorem example_MSO_zero_boundary_counterexample :
    (0 : ℕ) ≤ 1 ∧ (0 : ℕ) ≤ 0 ∧
      ¬ msoTPDS.toPushdownSystem.Reach (msoQ, msoTrace 0 0) (msoQ, msoTrace 1 0) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [msoTPDS_reach_iff]
  omega

/-- Grid embedding `(x, y) ↦ (0, [a^{x+1} b^{y+1}])` realizing the infinite grid `(ℕ × ℕ, ≤)`
inside `ConfGraph(msoTPDS)` (`main.tex` lines 610–613). -/
@[expose] def msoGridNode (x y : ℕ) : msoTPDS.toPushdownSystem.Conf :=
  (msoQ, msoTrace (x + 1) (y + 1))

theorem msoGridNode_injective {x₁ y₁ x₂ y₂ : ℕ} (h : msoGridNode x₁ y₁ = msoGridNode x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have ht := msoTrace_injective (congrArg Prod.snd h)
  omega

/-- On the positive quadrant `{c | (0, [ab]) ⊢* c}`, reachability in `msoTPDS` coincides exactly
with the componentwise order `(ℕ × ℕ, ≤)`. -/
theorem msoTPDS_reach_gridNode_iff (x y x' y' : ℕ) :
    msoTPDS.toPushdownSystem.Reach (msoGridNode x y) (msoGridNode x' y') ↔
      x ≤ x' ∧ y ≤ y' := by
  rw [msoGridNode, msoGridNode, msoTPDS_reach_iff]
  omega

theorem msoTPDS_mem_grid_iff (c : msoTPDS.toPushdownSystem.Conf) :
    msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) c ↔ ∃ x y : ℕ, c = msoGridNode x y := by
  rcases c with ⟨p, t⟩
  have hp : p = msoQ :=
    Fin.ext (by simp [msoQ]; have := p.isLt; change p.val < 1 at this; omega)
  subst hp
  obtain ⟨k, ℓ, rfl⟩ := msoTrace_surjective t
  rw [msoGridNode, msoTPDS_reach_iff]
  constructor
  · rintro ⟨hk, hℓ⟩
    have hk1 : 1 ≤ k := by omega
    have hℓ1 : 1 ≤ ℓ := by omega
    refine ⟨k - 1, ℓ - 1, ?_⟩
    simp only [msoGridNode, Prod.mk.injEq, true_and]
    congr 1 <;> omega
  · rintro ⟨x, y, h⟩
    obtain ⟨hk, hℓ⟩ := msoTrace_injective (congrArg Prod.snd h)
    omega

/-- First-order characterization of horizontal grid adjacency `(x, y) → (x + 1, y)` in
`ConfGraph(msoTPDS)`. -/
theorem msoTPDS_right_iff (x y x' y' : ℕ) :
    (msoTPDS.toPushdownSystem.Step (msoGridNode x y) (msoGridNode x' y') ∧
      ∃ u : msoTPDS.toPushdownSystem.Conf,
        msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) u ∧
        ¬ msoTPDS.toPushdownSystem.Reach (msoGridNode 0 1) u ∧
        msoTPDS.toPushdownSystem.Reach u (msoGridNode x' y') ∧
        ¬ msoTPDS.toPushdownSystem.Reach u (msoGridNode x y)) ↔
      x' = x + 1 ∧ y' = y := by
  constructor
  · rintro ⟨hstep, u, hgrid, hnotey, hud, hnotuc⟩
    obtain ⟨ux, uy, rfl⟩ := (msoTPDS_mem_grid_iff u).mp hgrid
    rw [msoTPDS_reach_gridNode_iff] at hnotey hud hnotuc
    rw [msoGridNode, msoGridNode, msoTPDS_step_iff] at hstep
    omega
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    refine ⟨(msoTPDS_step_iff (x + 1) (y + 1) (x + 1 + 1) (y + 1)).mpr
        (Or.inl ⟨by omega, rfl, rfl⟩),
      msoGridNode (x + 1) 0, ?_, ?_, ?_, ?_⟩
    · exact (msoTPDS_reach_gridNode_iff 0 0 (x + 1) 0).mpr ⟨by omega, by omega⟩
    · rw [msoTPDS_reach_gridNode_iff]; omega
    · exact (msoTPDS_reach_gridNode_iff (x + 1) 0 (x + 1) y).mpr ⟨le_rfl, by omega⟩
    · rw [msoTPDS_reach_gridNode_iff]; omega

/-- First-order characterization of vertical grid adjacency `(x, y) → (x, y + 1)` in
`ConfGraph(msoTPDS)`. -/
theorem msoTPDS_up_iff (x y x' y' : ℕ) :
    (msoTPDS.toPushdownSystem.Step (msoGridNode x y) (msoGridNode x' y') ∧
      ∃ u : msoTPDS.toPushdownSystem.Conf,
        msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) u ∧
        ¬ msoTPDS.toPushdownSystem.Reach (msoGridNode 1 0) u ∧
        msoTPDS.toPushdownSystem.Reach u (msoGridNode x' y') ∧
        ¬ msoTPDS.toPushdownSystem.Reach u (msoGridNode x y)) ↔
      x' = x ∧ y' = y + 1 := by
  constructor
  · rintro ⟨hstep, u, hgrid, hnotex, hud, hnotuc⟩
    obtain ⟨ux, uy, rfl⟩ := (msoTPDS_mem_grid_iff u).mp hgrid
    rw [msoTPDS_reach_gridNode_iff] at hnotex hud hnotuc
    rw [msoGridNode, msoGridNode, msoTPDS_step_iff] at hstep
    omega
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    refine ⟨(msoTPDS_step_iff (x + 1) (y + 1) (x + 1) (y + 1 + 1)).mpr
        (Or.inr ⟨by omega, rfl, rfl⟩),
      msoGridNode 0 (y + 1), ?_, ?_, ?_, ?_⟩
    · exact (msoTPDS_reach_gridNode_iff 0 0 0 (y + 1)).mpr ⟨by omega, by omega⟩
    · rw [msoTPDS_reach_gridNode_iff]; omega
    · exact (msoTPDS_reach_gridNode_iff 0 (y + 1) x (y + 1)).mpr ⟨by omega, le_rfl⟩
    · rw [msoTPDS_reach_gridNode_iff]; omega


end Papers.arxiv_2507_15733
