module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.ExtensionLemmaStage

/-!
# One-Step Stage Advancement for the First Extension Lemma

This module formalizes the one-step stage advancement $H_{q-1} \to H_q$ (`cantor_robinson.tex`,
lines 2772–3582) for Juvenal Murwanashyaka, *"A non-sequential arithmetical theory with pairing"*
(`arXiv:2509.15191v1`):

Given an extension stage `st : ExtStage k d N X a F` with `d + 2 * (st.q + 1) < N` and an element
in $\mathcal{W}_k(X \cup \{a\}) \setminus D_{q-1}$, `advanceStage` adjoins one $\prec$-minimal
$\mathbb{Z}$-orbit `tOrbit g`, establishes closure agreement on `dom'`, injectivity, backward
`bPair`/`rMap`/`aMap` preservation, and packages the next `ExtStage`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

/-! ### Helper for base-case backward $\mathcal{R}_m / \mathcal{A}_n$ reflection -/

private theorem no_fresh_of_tPrec_image {k d : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    {w z : ↥TSet} (hwBase : w ∈ wSet (k + d) X) (hlt : tPrec z (F w)) :
    ∀ (n' : ℕ) (m' : ℤ), 0 < n' →
      (∀ s : ℤ, ⟨dConst n' s, dConst_mem_TSet n' s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
      ¬ tPrecEq ⟨dConst n' m', dConst_mem_TSet n' m'⟩ z :=
  fun n' m' hn0 hfr hle ↦ no_fresh_of_mem_wSet hwBase n' m' hn0 hfr (hle.trans hlt.tPrecEq)

private theorem no_fresh_tSuccZ_pair {k d : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    {r : ℤ} {u z : ↥TSet}
    (hno : ∀ (n' : ℕ) (m' : ℤ), 0 < n' →
      (∀ s : ℤ, ⟨dConst n' s, dConst_mem_TSet n' s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
      ¬ tPrecEq ⟨dConst n' m', dConst_mem_TSet n' m'⟩ z)
    (hlt : tPrec u z) :
    (∀ (n' : ℕ) (m' : ℤ), 0 < n' →
      (∀ s : ℤ, ⟨dConst n' s, dConst_mem_TSet n' s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
      ¬ tPrecEq ⟨dConst n' m', dConst_mem_TSet n' m'⟩ u) ∧
    (∀ (n' : ℕ) (m' : ℤ), 0 < n' →
      (∀ s : ℤ, ⟨dConst n' s, dConst_mem_TSet n' s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
      ¬ tPrecEq ⟨dConst n' m', dConst_mem_TSet n' m'⟩ (tSuccZ r u)) := by
  refine ⟨fun n' m' hn0 hfr hle ↦ hno n' m' hn0 hfr (hle.trans hlt.tPrecEq),
    fun n' m' hn0 hfr hle ↦ ?_⟩
  rw [tPrecEq_def] at hle
  rcases hle with heq_d | hlt_d
  · exact hno n' m' hn0 hfr (heq_d ▸ (tPrec_tSuccZ_left r hlt).tPrecEq)
  · have hlt' : tPrec ⟨dConst n' m', dConst_mem_TSet n' m'⟩ u :=
      (tPrec_tSuccZ_iff 0 r _ _).mp (by simpa [tSuccZ_zero] using hlt_d)
    exact hno n' m' hn0 hfr (tPrec_trans hlt' hlt).tPrecEq

/-! ### One-step stage advancement (`H_{q-1} → H_q`) -/

/-- Advance an extension stage `st` by one $\prec$-minimal orbit in
$\mathcal{W}_k(X \cup \{a\}) \setminus D_{q-1}$ (`cantor_robinson.tex`, lines 2772–3582). -/
theorem advanceStage {k d N : ℕ} {X : Set ↥TSet} (hX : X.Finite) {a : ↥TSet}
    {F : ↥TSet → ↥TSet} (hgoodF : IsGoodOn (wSet (k + N) X) F)
    (hF : IsLTEmbeddingOn (wSet (k + N) X) F)
    (hreflect : ∀ r < k + N, ∀ w ∈ wSet r X, ∀ y₀ y₁ : ↥TSet,
      (F w).1 = bPair y₀.1 y₁.1 → y₀ ∈ F '' wSet (r + 1) X ∧ y₁ ∈ F '' wSet (r + 1) X)
    (st : ExtStage k d N X a F) (hq_bound : d + 2 * (st.q + 1) < N)
    (hnot_full : (wSet k (insert a X) \ st.dom).Nonempty) :
    ∃ st' : ExtStage k d N X a F,
      st'.q = st.q + 1 ∧ st.dom ⊂ st'.dom ∧ ∀ w ∈ st.dom, st'.map w = st.map w := by
  classical
  let W := wSet k (insert a X)
  let M := N - d
  have hkdM : k + d + M = k + N := by omega
  have hM1 : 1 ≤ M := by omega
  have h2q1_lt : 2 * (st.q + 1) < M := by omega
  -- 1. Pick a ≺-minimal g₀ in W \ st.dom and adjust inside its orbit.
  obtain ⟨g₀, hg₀_mem, hmin₀⟩ :=
    exists_minimal_tPrec_of_finite (hX.insert a) k (S := W \ st.dom) Set.sdiff_subset hnot_full
  obtain ⟨g, _, hgW, hgD, hmin, hno_shift⟩ :=
    exists_orbit_rep_avoiding_shifted_rMap_aMap st.dom_closed_succ st.dom_closed_pred
      hg₀_mem.1 hg₀_mem.2 (fun r {_} hw ↦ tSuccZ_mem_wSet r hw) hmin₀
  have hdom_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ st.dom → tSuccZ r w ∈ st.dom := fun r {_} hw ↦
    (IsLTHomOn.tSuccZ_of_closed st.dom_closed_succ st.dom_closed_pred
      (fun z hz ↦ st.emb.tSucc_eq hz) r hw).1
  have hmap_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ st.dom →
      st.map (tSuccZ r w) = tSuccZ r (st.map w) := fun r {_} hw ↦
    (IsLTHomOn.tSuccZ_of_closed st.dom_closed_succ st.dom_closed_pred
      (fun z hz ↦ st.emb.tSucc_eq hz) r hw).2
  have horb_disj : ∀ w ∈ tOrbit g, w ∉ st.dom := by
    rintro w ⟨r, rfl⟩ hw
    have := hdom_succZ (-r) hw
    rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
    exact hgD this
  have horb_sub_W : tOrbit g ⊆ W := by
    rintro _ ⟨r, rfl⟩; exact tSuccZ_mem_wSet r hgW
  -- 2. Choose fresh constant row qStar > 0 avoiding vUnion (st.map '' st.dom ∪ F '' wSet (k+d) X).
  have hfinV : (vSet k (insert a X)).Finite := vSet_finite k (hX.insert a)
  let A_dom : Set ↥TSet := {v : ↥TSet | v ∈ vSet k (insert a X) ∧ v ∈ st.dom}
  have hA_fin : A_dom.Finite := hfinV.subset (fun _ hv ↦ hv.1)
  have hA_gen : ∀ w ∈ st.dom, ∃ v ∈ A_dom, ∃ r : ℤ, w = tSuccZ r v := by
    intro w hw
    rcases mem_wSet_iff.mp (st.dom_sub hw) with ⟨r, v, hvV, rfl⟩
    have hvD : v ∈ st.dom := by
      have := hdom_succZ (-r) hw
      rwa [← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
    exact ⟨v, ⟨hvV, hvD⟩, r, rfl⟩
  have hF_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ wSet (k + d) X →
      F (tSuccZ r w) = tSuccZ r (F w) := fun r {_} hw ↦
    (IsLTHomOn.tSuccZ_of_closed (wSet_closed_tSucc (k + d) X) (wSet_closed_tPred (k + d) X)
      (fun z hz ↦ hF.tSucc_eq (wSet_mono_left (by omega) X hz)) r hw).2
  have hfinVX : (vSet (k + d) X).Finite := vSet_finite (k + d) hX
  obtain ⟨qStar0, _, hqStar0⟩ := exists_fresh_dConst_row_notMem_vUnion
    ((hA_fin.image st.map).union (hfinVX.image F))
  let qStar := max 1 qStar0
  have hqStar_pos : 0 < qStar := by omega
  have hqStar_fresh_dom : ∀ s : ℤ,
      ⟨dConst qStar s, dConst_mem_TSet qStar s⟩ ∉ vUnion (st.map '' st.dom) :=
    notMem_vUnion_image_of_orbit_gens hmap_succZ hA_gen (fun _ hv ↦ hv.2) (fun s hs ↦
      hqStar0 qStar (le_max_right 1 qStar0) s (vUnion_mono Set.subset_union_left hs))
  have hqStar_fresh_F : ∀ s : ℤ,
      ⟨dConst qStar s, dConst_mem_TSet qStar s⟩ ∉ vUnion (F '' wSet (k + d) X) :=
    notMem_vUnion_image_of_orbit_gens hF_succZ
      (fun w hw ↦ by rcases mem_wSet_iff.mp hw with ⟨r, v, hv, rfl⟩; exact ⟨v, hv, r, rfl⟩)
      (vSet_subset_wSet (k + d) X)
      (fun s hs ↦ hqStar0 qStar (le_max_right 1 qStar0) s (vUnion_mono Set.subset_union_right hs))
  have hstep_down := (isStepDownwardClosed_def W st.dom).mp st.dom_step_down
  -- 3. Define yG, dom', map', rk'.
  obtain ⟨yG, hyG_bPair, hyG_rMap, hyG_aMap, hyG_dZero, hyG_fresh, hyG_chi⟩ :=
    step_target_well_defined st.emb st.good g qStar
  let dom' : Set ↥TSet := st.dom ∪ tOrbit g
  let map' : ↥TSet → ↥TSet := fun w ↦
    if hw : w ∈ st.dom then st.map w
    else if h : ∃ r : ℤ, w = tSuccZ r g then tSuccZ h.choose yG
    else w
  let rk' : ↥TSet → ℕ := fun w ↦ if w ∈ st.dom then st.rk w else st.q + 1
  have hmap'_old : ∀ {w : ↥TSet}, w ∈ st.dom → map' w = st.map w := fun hw ↦ by
    simp only [map', hw, ↓reduceDIte]
  have hmap'_orb : ∀ (r : ℤ), map' (tSuccZ r g) = tSuccZ r yG := fun r ↦ by
    have hnot : tSuccZ r g ∉ st.dom := horb_disj _ ⟨r, rfl⟩
    have hex : ∃ s : ℤ, tSuccZ r g = tSuccZ s g := ⟨r, rfl⟩
    simp only [map', hnot, ↓reduceDIte, hex]
    rw [(tSuccZ_injective_exponent g hex.choose_spec).symm]
  have hmap'_g : map' g = yG := by simpa [tSuccZ_zero] using hmap'_orb 0
  have hdom'_sub_W : dom' ⊆ W := Set.union_subset st.dom_sub horb_sub_W
  have hdom'_closed_succ : ∀ w ∈ dom', tSucc w ∈ dom' := by
    rintro w (hw | ⟨r, rfl⟩)
    · exact Or.inl (st.dom_closed_succ w hw)
    · exact Or.inr ⟨r + 1, by rw [tSuccZ_add_one]⟩
  have hdom'_closed_pred : ∀ w ∈ dom', tPred w ∈ dom' := by
    rintro w (hw | ⟨r, rfl⟩)
    · exact Or.inl (st.dom_closed_pred w hw)
    · exact Or.inr ⟨r - 1, by rw [tSuccZ_sub_one]⟩
  have hmap'_succ : ∀ w ∈ dom', map' (tSucc w) = tSucc (map' w) := by
    rintro w (hw | ⟨r, rfl⟩)
    · rw [hmap'_old (st.dom_closed_succ w hw), hmap'_old hw, st.emb.tSucc_eq hw]
    · rw [← tSuccZ_add_one, hmap'_orb (r + 1), hmap'_orb r, tSuccZ_add_one]
  have hmap'_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ dom' → map' (tSuccZ r w) = tSuccZ r (map' w) :=
    fun r {_} hw ↦ (IsLTHomOn.tSuccZ_of_closed hdom'_closed_succ hdom'_closed_pred
      hmap'_succ r hw).2
  have hdom'_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ dom' → tSuccZ r w ∈ dom' :=
    fun r {_} hw ↦ (IsLTHomOn.tSuccZ_of_closed hdom'_closed_succ hdom'_closed_pred
      hmap'_succ r hw).1
  have hrk'_le : ∀ w ∈ dom', rk' w ≤ st.q + 1 := fun w _ ↦ by
    by_cases h : w ∈ st.dom
    · simp only [rk', h, ↓reduceIte]; exact Nat.le_succ_of_le (st.rk_le w h)
    · simp only [rk', h, ↓reduceIte]; exact le_rfl
  have hprec_in_dom : ∀ {u w : ↥TSet}, u ∈ W → w ∈ tOrbit g → tPrec u w → u ∈ st.dom := by
    intro u w huW hw hlt
    rcases hw with ⟨r, rfl⟩
    by_contra huD
    exact hmin u ⟨huW, huD⟩ ((tPrec_tSuccZ_iff 0 r u g).mp (by simpa [tSuccZ_zero] using hlt))
  have hdom'_step_down : IsStepDownwardClosed W dom' := by
    rw [isStepDownwardClosed_def]
    refine ⟨?_, ?_, ?_⟩
    · intro u v w huW hvW hwD hbp
      rcases hwD with hwOld | hwOrb
      · have hch := hstep_down.1 u v w huW hvW hwOld hbp
        exact ⟨Or.inl hch.1, Or.inl hch.2⟩
      · have huOld : u ∈ st.dom := hprec_in_dom huW hwOrb (by
          have := tPrec_left_of_bPair u v
          rwa [show (⟨bPair u.1 v.1, _⟩ : ↥TSet) = w from Subtype.ext hbp.symm] at this)
        have hvOld : v ∈ st.dom := hprec_in_dom hvW hwOrb (by
          have := tPrec_right_of_bPair u v
          rwa [show (⟨bPair u.1 v.1, _⟩ : ↥TSet) = w from Subtype.ext hbp.symm] at this)
        exact ⟨Or.inl huOld, Or.inl hvOld⟩
    · intro m u w huW hwD hrm
      rcases hwD with hwOld | hwOrb
      · exact Or.inl (hstep_down.2.1 m u w huW hwOld hrm)
      · exact Or.inl (hprec_in_dom huW hwOrb (by
          have := tPrec_of_rMap m u
          rwa [show (⟨rMap m u.1, _⟩ : ↥TSet) = w from Subtype.ext hrm.symm] at this))
    · intro n hn u w huW hwD ham
      rcases hwD with hwOld | hwOrb
      · exact Or.inl (hstep_down.2.2 n hn u w huW hwOld ham)
      · exact Or.inl (hprec_in_dom huW hwOrb (by
          have := tPrec_of_aMap hn u
          rwa [show (⟨aMap n u.1, _⟩ : ↥TSet) = w from Subtype.ext ham.symm] at this))
  -- 4. map' is Good on dom'.
  have hgood' : IsGoodOn dom' map' := by
    rw [isGoodOn_iff]
    refine ⟨?_, ?_⟩
    · rintro w (hw | ⟨r, rfl⟩) hne
      · rw [hmap'_old hw] at hne ⊢
        exact st.good.not_isDZero_of_ne hw hne
      · rw [hmap'_orb r] at hne ⊢
        by_cases hDg : IsDZero g
        · exact absurd (congrArg (tSuccZ r) (hyG_dZero hDg)) hne
        · refine ⟨fun h ↦ hDg ((isDZero_tSuccZ_iff r g).mp h), fun h ↦ ?_⟩
          have hyD : IsDZero yG := (isDZero_tSuccZ_iff r yG).mp h
          rw [isDZero_def] at hyD; rcases hyD with ⟨m₀, hm₀⟩
          by_cases hbp : ∃ u ∈ st.dom, ∃ v ∈ st.dom, g.1 = bPair u.1 v.1
          · rcases hbp with ⟨u, hu, v, hv, hguv⟩
            exact dConst_ne_bPair 0 m₀ _ _ (hm₀.symm.trans (hyG_bPair u v hu hv hguv))
          · by_cases hrm : ∃ (m : ℤ) (v : ↥TSet), v ∈ st.dom ∧ g.1 = rMap m v.1
            · rcases hrm with ⟨m, v, hv, hgv⟩
              exact dConst_ne_rMap 0 m₀ m _ (hm₀.symm.trans (hyG_rMap m v hv hgv))
            · by_cases ham : ∃ (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ st.dom ∧ g.1 = aMap n v.1
              · rcases ham with ⟨n, v, hn3, hv, hgv⟩
                exact dConst_ne_aMap 0 m₀ (by omega) _ (hm₀.symm.trans (hyG_aMap n v hn3 hv hgv))
              · have hfr := hyG_fresh hDg hbp hrm ham
                rw [hfr] at hm₀; have := (dConst_inj.mp hm₀).1; omega
    · rintro w (hw | ⟨r, rfl⟩)
      · rw [hmap'_old hw]; exact st.good.tChi_eq hw
      · rw [hmap'_orb r, tChi_tSuccZ, tChi_tSuccZ, hyG_chi]
  -- 5. map' is an L_T-homomorphism on dom'.
  have hhom_bPair : ∀ {u v w : ↥TSet}, u ∈ dom' → v ∈ dom' → w ∈ dom' →
      w.1 = bPair u.1 v.1 → (map' w).1 = bPair (map' u).1 (map' v).1 := by
    intro u v w hu hv hw hbp
    rcases hw with hwD | ⟨r, rfl⟩
    · have hch := hstep_down.1 u v w (hdom'_sub_W hu) (hdom'_sub_W hv) hwD hbp
      rw [hmap'_old hwD, hmap'_old hch.1, hmap'_old hch.2]
      exact (st.emb.isLTMinusEmbeddingOn.bPair_iff hch.1 hch.2 hwD).mp hbp
    · have huD : u ∈ st.dom := hprec_in_dom (hdom'_sub_W hu) ⟨r, rfl⟩ (by
        have := tPrec_left_of_bPair u v
        rwa [show (⟨bPair u.1 v.1, _⟩ : ↥TSet) = tSuccZ r g from Subtype.ext hbp.symm] at this)
      have hvD : v ∈ st.dom := hprec_in_dom (hdom'_sub_W hv) ⟨r, rfl⟩ (by
        have := tPrec_right_of_bPair u v
        rwa [show (⟨bPair u.1 v.1, _⟩ : ↥TSet) = tSuccZ r g from Subtype.ext hbp.symm] at this)
      have hg_bp : g.1 = bPair u.1 (tSuccZ (-r) v).1 := by
        have h1 : tSuccZ (-r) (tSuccZ r g) = tSuccZ (-r) ⟨bPair u.1 v.1, bPair_mem_TSet u.2 v.2⟩ :=
          congrArg (tSuccZ (-r)) (Subtype.ext hbp)
        rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero, tSuccZ_bPair] at h1
        exact congrArg Subtype.val h1
      have hv'D : tSuccZ (-r) v ∈ st.dom := hdom_succZ (-r) hvD
      have hyG_eq : yG.1 = bPair (st.map u).1 (st.map (tSuccZ (-r) v)).1 :=
        hyG_bPair u (tSuccZ (-r) v) huD hv'D hg_bp
      rw [hmap'_orb r, hmap'_old huD, hmap'_old hvD]
      have hyG' : yG = ⟨bPair (st.map u).1 (tSuccZ (-r) (st.map v)).1,
          bPair_mem_TSet (st.map u).2 (tSuccZ (-r) (st.map v)).2⟩ := by
        apply Subtype.ext; rw [hyG_eq, hmap_succZ (-r) hvD]
      rw [hyG', tSuccZ_bPair, ← tSuccZ_add, add_neg_cancel, tSuccZ_zero]
  have hhom_rMap : ∀ {m : ℤ} {u w : ↥TSet}, u ∈ dom' → w ∈ dom' →
      w.1 = rMap m u.1 → (map' w).1 = rMap m (map' u).1 := by
    intro m u w hu hw hrm
    rcases hw with hwD | ⟨r, rfl⟩
    · have huD := hstep_down.2.1 m u w (hdom'_sub_W hu) hwD hrm
      rw [hmap'_old hwD, hmap'_old huD]
      exact (st.emb.isLTMinusEmbeddingOn.rMap_iff m huD hwD).mp hrm
    · have huD : u ∈ st.dom := hprec_in_dom (hdom'_sub_W hu) ⟨r, rfl⟩ (by
        have := tPrec_of_rMap m u
        rwa [show (⟨rMap m u.1, _⟩ : ↥TSet) = tSuccZ r g from Subtype.ext hrm.symm] at this)
      have hr0 : r = 0 := by
        by_contra hne
        exact (hno_shift r hne u huD).1 m hrm
      subst hr0
      rw [tSuccZ_zero] at hrm ⊢
      rw [hmap'_g, hmap'_old huD]
      exact hyG_rMap m u huD hrm
  have hhom_aMap : ∀ {n : ℕ}, 2 ≤ n → ∀ {u w : ↥TSet}, u ∈ dom' → w ∈ dom' →
      w.1 = aMap n u.1 → (map' w).1 = aMap n (map' u).1 := by
    intro n hn u w hu hw ham
    obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
    · rw [aMap_two] at ham ⊢
      exact hhom_bPair hu hu hw ham
    · rcases hw with hwD | ⟨r, rfl⟩
      · have huD := hstep_down.2.2 n (by omega) u w (hdom'_sub_W hu) hwD ham
        rw [hmap'_old hwD, hmap'_old huD]
        exact (st.emb.isLTMinusEmbeddingOn.aMap_iff (by omega) huD hwD).mp ham
      · have huD : u ∈ st.dom := hprec_in_dom (hdom'_sub_W hu) ⟨r, rfl⟩ (by
          have := tPrec_of_aMap (by omega) u
          rwa [show (⟨aMap n u.1, _⟩ : ↥TSet) = tSuccZ r g from Subtype.ext ham.symm] at this)
        have hr0 : r = 0 := by
          by_contra hne
          exact (hno_shift r hne u huD).2 n hn3 ham
        subst hr0
        rw [tSuccZ_zero] at ham ⊢
        rw [hmap'_g, hmap'_old huD]
        exact hyG_aMap n u hn3 huD ham
  -- 6. Closure agreement on all of dom' for any closure extension L' at depth M' ≥ 2 * (st.q + 1).
  obtain ⟨L, _, hL_inj, _, hL_bp, hL_am, hL_rm, hL_ag, hL_d0⟩ :=
    nthClosureLemma (k := k + d) (N := M) hM1
      (hkdM ▸ hgoodF) (hkdM ▸ hF.isLTMinusEmbeddingOn)
      (fun r hr w hw y₀ y₁ hp ↦ hreflect r (by omega) w hw y₀ y₁ hp)
  rw [wSet_insert_dZeroElem] at hL_inj hL_bp hL_am hL_rm
  have hdom'_eq_L : ∀ {M' : ℕ} {L' : ↥TSet → ↥TSet},
      2 * (st.q + 1) ≤ M' →
      (∀ u v w : ↥TSet,
        u ∈ clSet (M' - 1) (wSet (k + d) X ∪ dZeroSet) →
        v ∈ clSet (M' - 1) (wSet (k + d) X ∪ dZeroSet) →
        w ∈ clSet M' (wSet (k + d) X ∪ dZeroSet) → w.1 = bPair u.1 v.1 →
        (L' w).1 = bPair (L' u).1 (L' v).1) →
      (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet,
        u ∈ clSet (M' - 1) (wSet (k + d) X ∪ dZeroSet) →
        w ∈ clSet M' (wSet (k + d) X ∪ dZeroSet) →
        w.1 = aMap n u.1 → (L' w).1 = aMap n (L' u).1) →
      (∀ (m : ℤ) (u w : ↥TSet),
        u ∈ clSet (M' - 1) (wSet (k + d) X ∪ dZeroSet) →
        w ∈ clSet M' (wSet (k + d) X ∪ dZeroSet) →
        w.1 = rMap m u.1 → (L' w).1 = rMap m (L' u).1) →
      (∀ w ∈ wSet (k + d) X, L' w = F w) →
      (∀ w : ↥TSet, IsDZero w → L' w = w) →
      ∀ w ∈ dom',
        (∀ (n : ℕ) (m : ℤ), 0 < n →
          (∀ s : ℤ, ⟨dConst n s, dConst_mem_TSet n s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
          ¬ tPrecEq ⟨dConst n m, dConst_mem_TSet n m⟩ (map' w)) →
        w ∈ clSet (2 * rk' w) (wSet (k + d) X ∪ dZeroSet) ∧ map' w = L' w := by
    intro M' L' hM' hbp' ham' hrm' hag' hd0' w hw hno
    let Y := wSet (k + d) X ∪ dZeroSet
    have hst' := stage_eq_clLift_of_no_fresh st (M := M') (by omega) hbp' ham' hrm' hag' hd0'
    rcases hw with hwOld | ⟨r, rfl⟩
    · simp only [rk', hwOld, ↓reduceIte]
      rw [hmap'_old hwOld] at hno ⊢
      exact hst' w hwOld hno
    · have hnotOld : tSuccZ r g ∉ st.dom := horb_disj _ ⟨r, rfl⟩
      simp only [rk', hnotOld, ↓reduceIte]
      rw [hmap'_orb r] at hno ⊢
      by_cases hDg : IsDZero g
      · have hd_rg : IsDZero (tSuccZ r g) := (isDZero_tSuccZ_iff r g).mpr hDg
        refine ⟨subset_clSet _ Y (Or.inr (mem_dZeroSet_iff.mpr hd_rg)), ?_⟩
        rw [hyG_dZero hDg, hd0' _ hd_rg]
      · by_cases hbp : ∃ u ∈ st.dom, ∃ v ∈ st.dom, g.1 = bPair u.1 v.1
        · rcases hbp with ⟨u, huD, v, hvD, hguv⟩
          have hrg_bp : (tSuccZ r g).1 = bPair u.1 (tSuccZ r v).1 := by
            have hg_eq : g = ⟨bPair u.1 v.1, bPair_mem_TSet u.2 v.2⟩ := Subtype.ext hguv
            rw [hg_eq, tSuccZ_bPair]
          have hrvD : tSuccZ r v ∈ st.dom := hdom_succZ r hvD
          have hryG : (tSuccZ r yG).1 = bPair (st.map u).1 (st.map (tSuccZ r v)).1 := by
            have hy_eq : yG = ⟨bPair (st.map u).1 (st.map v).1,
                bPair_mem_TSet (st.map u).2 (st.map v).2⟩ :=
              Subtype.ext (hyG_bPair u v huD hvD hguv)
            rw [hy_eq, tSuccZ_bPair, hmap_succZ r hvD]
          have hlt_u : tPrec (st.map u) (tSuccZ r yG) := by
            have := tPrec_left_of_bPair (st.map u) (st.map (tSuccZ r v))
            rwa [show (⟨bPair (st.map u).1 (st.map (tSuccZ r v)).1, _⟩ : ↥TSet) = tSuccZ r yG
              from Subtype.ext hryG.symm] at this
          have hlt_rv : tPrec (st.map (tSuccZ r v)) (tSuccZ r yG) := by
            have := tPrec_right_of_bPair (st.map u) (st.map (tSuccZ r v))
            rwa [show (⟨bPair (st.map u).1 (st.map (tSuccZ r v)).1, _⟩ : ↥TSet) = tSuccZ r yG
              from Subtype.ext hryG.symm] at this
          obtain ⟨hu_cl, huL⟩ := hst' u huD (no_fresh_tSuccZ_pair (r := 0) hno hlt_u).1
          obtain ⟨hrv_cl, hrvL⟩ := hst' (tSuccZ r v) hrvD
            (no_fresh_tSuccZ_pair (r := 0) hno hlt_rv).1
          have hu_2q : u ∈ clSet (2 * st.q) Y :=
            clSet_mono_left (Nat.mul_le_mul_left 2 (st.rk_le u huD)) Y hu_cl
          have hrv_2q : tSuccZ r v ∈ clSet (2 * st.q) Y :=
            clSet_mono_left (Nat.mul_le_mul_left 2 (st.rk_le _ hrvD)) Y hrv_cl
          have hrg_cl : tSuccZ r g ∈ clSet (2 * (st.q + 1)) Y := by
            have := bPair_mem_clSet hu_2q hrv_2q
            rw [show (⟨bPair u.1 (tSuccZ r v).1, bPair_mem_TSet u.2 (tSuccZ r v).2⟩ : ↥TSet) =
              tSuccZ r g from Subtype.ext hrg_bp.symm] at this
            exact clSet_mono_left (by omega) Y this
          refine ⟨hrg_cl, Subtype.ext ?_⟩
          have hLw := hbp' u (tSuccZ r v) (tSuccZ r g)
            (clSet_mono_left (by omega) Y hu_2q) (clSet_mono_left (by omega) Y hrv_2q)
            (clSet_mono_left (by omega) Y hrg_cl) hrg_bp
          rw [hryG, huL, hrvL, hLw]
        · by_cases hrm : ∃ (m : ℤ) (v : ↥TSet), v ∈ st.dom ∧ g.1 = rMap m v.1
          · rcases hrm with ⟨m, v, hvD, hgv⟩
            have hy_eq : yG = ⟨rMap m (st.map v).1, rMap_mem_TSet m (st.map v).2⟩ :=
              Subtype.ext (hyG_rMap m v hvD hgv)
            have hlt_v : tPrec (st.map v) (tSuccZ r yG) := by
              rw [hy_eq]; exact tPrec_tSuccZ_right r (tPrec_of_rMap m (st.map v))
            have hno_pair := no_fresh_tSuccZ_pair (r := r) hno hlt_v
            obtain ⟨hv_cl, hvL⟩ := hst' v hvD hno_pair.1
            have hrvD : tSuccZ r v ∈ st.dom := hdom_succZ r hvD
            obtain ⟨hrv_cl, hrvL⟩ := hst' (tSuccZ r v) hrvD
              (by rw [hmap_succZ r hvD]; exact hno_pair.2)
            have hv_2q : v ∈ clSet (2 * st.q) Y :=
              clSet_mono_left (Nat.mul_le_mul_left 2 (st.rk_le v hvD)) Y hv_cl
            have hrv_2q : tSuccZ r v ∈ clSet (2 * st.q) Y :=
              clSet_mono_left (Nat.mul_le_mul_left 2 (st.rk_le _ hrvD)) Y hrv_cl
            let g' : ↥TSet := ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩
            have hg'_cl : g' ∈ clSet (2 * st.q + 1) Y := rMap_mem_clSet (m - 1) hv_2q
            have hrg_bp : (tSuccZ r g).1 = bPair g'.1 (tSuccZ r v).1 := by
              have hg_eq : g = ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ := Subtype.ext hgv
              rw [hg_eq, tSuccZ_rMap_eq r m v]
            have hrg_cl : tSuccZ r g ∈ clSet (2 * (st.q + 1)) Y := by
              have := bPair_mem_clSet hg'_cl (clSet_mono_left (Nat.le_succ _) Y hrv_2q)
              rwa [show (⟨bPair g'.1 (tSuccZ r v).1, bPair_mem_TSet g'.2 (tSuccZ r v).2⟩ : ↥TSet) =
                tSuccZ r g from Subtype.ext hrg_bp.symm] at this
            refine ⟨hrg_cl, Subtype.ext ?_⟩
            have hLg' : (L' g').1 = rMap (m - 1) (L' v).1 :=
              hrm' (m - 1) v g' (clSet_mono_left (by omega) Y hv_2q)
                (clSet_mono_left (by omega) Y hg'_cl) rfl
            have hLw : (L' (tSuccZ r g)).1 = bPair (L' g').1 (L' (tSuccZ r v)).1 :=
              hbp' g' (tSuccZ r v) (tSuccZ r g)
                (clSet_mono_left (by omega) Y hg'_cl) (clSet_mono_left (by omega) Y hrv_2q)
                (clSet_mono_left (by omega) Y hrg_cl) hrg_bp
            have hry_val : (tSuccZ r yG).1 =
                bPair (rMap (m - 1) (st.map v).1) (st.map (tSuccZ r v)).1 := by
              rw [hy_eq, tSuccZ_rMap_eq r m (st.map v), hmap_succZ r hvD]
            rw [hry_val, hLw, hLg', hvL, hrvL]
          · by_cases ham : ∃ (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ st.dom ∧ g.1 = aMap n v.1
            · rcases ham with ⟨n, v, hn3, hvD, hgv⟩
              have hy_eq : yG = ⟨aMap n (st.map v).1, aMap_mem_TSet n (st.map v).2⟩ :=
                Subtype.ext (hyG_aMap n v hn3 hvD hgv)
              have hlt_v : tPrec (st.map v) (tSuccZ r yG) := by
                rw [hy_eq]; exact tPrec_tSuccZ_right r (tPrec_of_aMap (by omega) (st.map v))
              have hno_pair := no_fresh_tSuccZ_pair (r := r) hno hlt_v
              obtain ⟨hv_cl, hvL⟩ := hst' v hvD hno_pair.1
              have hrvD : tSuccZ r v ∈ st.dom := hdom_succZ r hvD
              obtain ⟨hrv_cl, hrvL⟩ := hst' (tSuccZ r v) hrvD
                (by rw [hmap_succZ r hvD]; exact hno_pair.2)
              have hv_2q : v ∈ clSet (2 * st.q) Y :=
                clSet_mono_left (Nat.mul_le_mul_left 2 (st.rk_le v hvD)) Y hv_cl
              have hrv_2q : tSuccZ r v ∈ clSet (2 * st.q) Y :=
                clSet_mono_left (Nat.mul_le_mul_left 2 (st.rk_le _ hrvD)) Y hrv_cl
              let g' : ↥TSet := ⟨aMap (n - 1) v.1, aMap_mem_TSet (n - 1) v.2⟩
              have hg'_cl : g' ∈ clSet (2 * st.q + 1) Y := aMap_mem_clSet (by omega) hv_2q
              have hrg_bp : (tSuccZ r g).1 = bPair g'.1 (tSuccZ r v).1 := by
                have hg_eq : g = ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ := Subtype.ext hgv
                rw [hg_eq, tSuccZ_aMap_eq r (by omega) v]
              have hrg_cl : tSuccZ r g ∈ clSet (2 * (st.q + 1)) Y := by
                have := bPair_mem_clSet hg'_cl (clSet_mono_left (Nat.le_succ _) Y hrv_2q)
                have hpair_eq : (⟨bPair g'.1 (tSuccZ r v).1,
                    bPair_mem_TSet g'.2 (tSuccZ r v).2⟩ : ↥TSet) = tSuccZ r g :=
                  Subtype.ext hrg_bp.symm
                rwa [hpair_eq] at this
              refine ⟨hrg_cl, Subtype.ext ?_⟩
              have hLg' : (L' g').1 = aMap (n - 1) (L' v).1 :=
                ham' (n - 1) (by omega) v g' (clSet_mono_left (by omega) Y hv_2q)
                  (clSet_mono_left (by omega) Y hg'_cl) rfl
              have hLw : (L' (tSuccZ r g)).1 = bPair (L' g').1 (L' (tSuccZ r v)).1 :=
                hbp' g' (tSuccZ r v) (tSuccZ r g)
                  (clSet_mono_left (by omega) Y hg'_cl) (clSet_mono_left (by omega) Y hrv_2q)
                  (clSet_mono_left (by omega) Y hrg_cl) hrg_bp
              have hry_val : (tSuccZ r yG).1 =
                  bPair (aMap (n - 1) (st.map v).1) (st.map (tSuccZ r v)).1 := by
                rw [hy_eq, tSuccZ_aMap_eq r (by omega) (st.map v), hmap_succZ r hvD]
              rw [hry_val, hLw, hLg', hvL, hrvL]
            · have hfr := hyG_fresh hDg hbp hrm ham
              have hle : tPrecEq ⟨dConst qStar (tChi g + r), dConst_mem_TSet qStar _⟩
                  (tSuccZ r yG) := by
                rw [hfr, tSuccZ_dConst, tPrecEq_def]; exact Or.inl rfl
              exact absurd hle (hno qStar (tChi g + r) hqStar_pos hqStar_fresh_F)
  -- 7. Injectivity of map' on dom' (`cantor_robinson.tex`, lines 3168–3313).
  have hmap'_inj : Set.InjOn map' dom' := by
    have hnot_eq_yG : ∀ w ∈ st.dom, st.map w ≠ yG := by
      intro w hwD hweq
      by_cases hwBase : w ∈ wSet (k + d) X
      · have hmap_wF : st.map w = F w := st.agree_base w ⟨st.dom_sub hwD, hwBase⟩
        have hno_g : ∀ (n : ℕ) (m : ℤ), 0 < n →
            (∀ s : ℤ, ⟨dConst n s, dConst_mem_TSet n s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
            ¬ tPrecEq ⟨dConst n m, dConst_mem_TSet n m⟩ (map' g) := by
          rw [hmap'_g, ← hweq, hmap_wF]
          exact no_fresh_of_mem_wSet hwBase
        obtain ⟨hg_cl, hgL⟩ := hdom'_eq_L (by omega) hL_bp hL_am hL_rm hL_ag hL_d0 g
          (Or.inr (mem_tOrbit_self g)) hno_g
        have hgM : g ∈ clSet M (wSet (k + d) X ∪ dZeroSet) := by
          have hrk_g : rk' g = st.q + 1 := by simp only [rk', hgD, ↓reduceIte]
          rw [hrk_g] at hg_cl; exact clSet_mono_left (by omega) _ hg_cl
        have hwM : w ∈ clSet M (wSet (k + d) X ∪ dZeroSet) := subset_clSet M _ (Or.inl hwBase)
        have hLeq : L w = L g := by rw [hL_ag w hwBase, ← hmap_wF, hweq, ← hmap'_g, hgL]
        exact hgD (hL_inj hwM hgM hLeq ▸ hwD)
      · have hrkw_pos : 0 < st.rk w := Nat.pos_of_ne_zero fun h0 ↦
          hwBase ((st.rk_zero_iff w hwD).mp h0).2
        by_cases hDg : IsDZero g
        · have hyGg : yG = g := hyG_dZero hDg
          rw [hyGg] at hweq
          have hw_eq : st.map w = w := st.good.eq_of_isDZero_image hwD (hweq.symm ▸ hDg)
          exact hgD ((hweq.symm.trans hw_eq) ▸ hwD)
        by_cases hfresh_g : (¬ ∃ u ∈ st.dom, ∃ v ∈ st.dom, g.1 = bPair u.1 v.1) ∧
            (¬ ∃ (m : ℤ) (v : ↥TSet), v ∈ st.dom ∧ g.1 = rMap m v.1) ∧
            (¬ ∃ (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ st.dom ∧ g.1 = aMap n v.1)
        · have hy_fr := hyG_fresh hDg hfresh_g.1 hfresh_g.2.1 hfresh_g.2.2
          exact hqStar_fresh_dom (tChi g) (subset_vUnion _ ⟨w, hwD, hweq.trans hy_fr⟩)
        have hyG_not_dConst : ∀ n m, yG.1 ≠ dConst n m := by
          intro n m heq
          by_cases hbp : ∃ u ∈ st.dom, ∃ v ∈ st.dom, g.1 = bPair u.1 v.1
          · rcases hbp with ⟨u, hu, v, hv, hguv⟩
            exact dConst_ne_bPair n m _ _ (heq.symm.trans (hyG_bPair u v hu hv hguv))
          · by_cases hrm : ∃ (m' : ℤ) (v : ↥TSet), v ∈ st.dom ∧ g.1 = rMap m' v.1
            · rcases hrm with ⟨m', v, hv, hgv⟩
              exact dConst_ne_rMap n m m' _ (heq.symm.trans (hyG_rMap m' v hv hgv))
            · by_cases ham : ∃ (n' : ℕ) (v : ↥TSet), 3 ≤ n' ∧ v ∈ st.dom ∧ g.1 = aMap n' v.1
              · rcases ham with ⟨n', v, hn3, hv, hgv⟩
                exact dConst_ne_aMap n m (by omega) _ (heq.symm.trans (hyG_aMap n' v hn3 hv hgv))
              · exact hfresh_g ⟨hbp, hrm, ham⟩
        rcases st.fresh_or_built w hwD hrkw_pos with
          hdw | ⟨w₀, hw₀, w₁, hw₁, _, _, hwbp⟩ | ⟨r, m, v, hvD, _, hwrm⟩ |
          ⟨r, n, v, hn3, hvD, _, hwam⟩ | ⟨n, m, _, hdw, _⟩
        · rw [st.good.fixes_dZero hwD hdw] at hweq
          rw [isDZero_def] at hdw; rcases hdw with ⟨r, hr⟩
          exact hyG_not_dConst 0 r ((congrArg Subtype.val hweq.symm).trans hr)
        · have hmw : (st.map w).1 = bPair (st.map w₀).1 (st.map w₁).1 :=
            (st.emb.isLTMinusEmbeddingOn.bPair_iff hw₀ hw₁ hwD).mp hwbp
          by_cases hbp : ∃ u ∈ st.dom, ∃ v ∈ st.dom, g.1 = bPair u.1 v.1
          · rcases hbp with ⟨u, hu, v, hv, hguv⟩
            have hpair := hmw.symm.trans
              ((congrArg Subtype.val hweq).trans (hyG_bPair u v hu hv hguv))
            rw [bPair_inj] at hpair
            have h1 : w₀ = u := st.emb.isLTMinusEmbeddingOn.injOn hw₀ hu (Subtype.ext hpair.1)
            have h2 : w₁ = v := st.emb.isLTMinusEmbeddingOn.injOn hw₁ hv (Subtype.ext hpair.2)
            have hgw : g = w := Subtype.ext (hguv.trans (by rw [← h1, ← h2, ← hwbp]))
            exact hgD (hgw.symm ▸ hwD)
          · by_cases hrm : ∃ (m : ℤ) (v : ↥TSet), v ∈ st.dom ∧ g.1 = rMap m v.1
            · rcases hrm with ⟨m, v, hv, hgv⟩
              have hpair := hmw.symm.trans ((congrArg Subtype.val hweq).trans (hyG_rMap m v hv hgv))
              rw [rMap_eq_bPair, bPair_inj] at hpair
              have h2 : w₁ = v := st.emb.isLTMinusEmbeddingOn.injOn hw₁ hv (Subtype.ext hpair.2)
              have h1 : w₀.1 = rMap (m - 1) v.1 :=
                (st.emb.isLTMinusEmbeddingOn.rMap_iff (m - 1) hv hw₀).mpr hpair.1
              have hgw : g = w := Subtype.ext (by rw [hgv, rMap_eq_bPair, hwbp, h1, h2])
              exact hgD (hgw.symm ▸ hwD)
            · by_cases ham : ∃ (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ st.dom ∧ g.1 = aMap n v.1
              · rcases ham with ⟨n, v, hn3, hv, hgv⟩
                have hpair := hmw.symm.trans
                  ((congrArg Subtype.val hweq).trans (hyG_aMap n v hn3 hv hgv))
                rw [aMap_eq_bPair (by omega), bPair_inj] at hpair
                have h2 : w₁ = v := st.emb.isLTMinusEmbeddingOn.injOn hw₁ hv (Subtype.ext hpair.2)
                have h1 : w₀.1 = aMap (n - 1) v.1 :=
                  (st.emb.isLTMinusEmbeddingOn.aMap_iff (by omega) hv hw₀).mpr hpair.1
                have hgw : g = w := Subtype.ext
                  (by rw [hgv, aMap_eq_bPair (by omega), hwbp, h1, h2])
                exact hgD (hgw.symm ▸ hwD)
              · exact hfresh_g ⟨hbp, hrm, ham⟩
        · have hw_eq : w = tSuccZ r ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ := Subtype.ext hwrm
          have hrm_dom : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) ∈ st.dom := by
            have := hdom_succZ (-r) hwD
            rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
          have hmw_rm : (st.map ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (st.map v).1 :=
            (st.emb.isLTMinusEmbeddingOn.rMap_iff m hvD hrm_dom).mp rfl
          have hyG_eq : yG = tSuccZ r ⟨rMap m (st.map v).1, rMap_mem_TSet m (st.map v).2⟩ := by
            rw [← hweq, hw_eq, hmap_succZ r hrm_dom]
            exact congrArg (tSuccZ r) (Subtype.ext hmw_rm)
          have hyG_bp : yG.1 = bPair (rMap (m - 1) (st.map v).1) (st.map (tSuccZ r v)).1 := by
            rw [hyG_eq, tSuccZ_rMap_eq r m (st.map v), hmap_succZ r hvD]
          by_cases hbp : ∃ u₀ ∈ st.dom, ∃ u₁ ∈ st.dom, g.1 = bPair u₀.1 u₁.1
          · rcases hbp with ⟨u₀, hu₀, u₁, hu₁, hgu⟩
            have hpair := hyG_bp.symm.trans (hyG_bPair u₀ u₁ hu₀ hu₁ hgu)
            rw [bPair_inj] at hpair
            have h1 : u₀.1 = rMap (m - 1) v.1 :=
              (st.emb.isLTMinusEmbeddingOn.rMap_iff (m - 1) hvD hu₀).mpr hpair.1.symm
            have h2 : u₁ = tSuccZ r v :=
              st.emb.isLTMinusEmbeddingOn.injOn hu₁ (hdom_succZ r hvD) (Subtype.ext hpair.2.symm)
            have hgw : g = w := Subtype.ext (by rw [hgu, h1, h2, hwrm, tSuccZ_rMap_eq r m v])
            exact hgD (hgw.symm ▸ hwD)
          · have hyG_shift : (tSuccZ (-r) yG).1 = rMap m (st.map v).1 := by
              rw [hyG_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
            by_cases hrm' : ∃ (m' : ℤ) (u : ↥TSet), u ∈ st.dom ∧ g.1 = rMap m' u.1
            · rcases hrm' with ⟨m', u, huD, hgu⟩
              have hyG0 : (tSuccZ 0 yG).1 = rMap m' (st.map u).1 := by
                rw [tSuccZ_zero]; exact hyG_rMap m' u huD hgu
              obtain ⟨hr0, hm_eq, hvu⟩ := bPair_shift_unique_rMap_rMap hyG_shift hyG0
              have hr_zero : r = 0 := by omega
              subst hr_zero; subst hm_eq
              have hv_eq : v = u := st.emb.isLTMinusEmbeddingOn.injOn hvD huD hvu
              have hgw : g = w := Subtype.ext (by rw [hgu, hwrm, tSuccZ_zero, hv_eq])
              exact hgD (hgw.symm ▸ hwD)
            · by_cases ham' : ∃ (n' : ℕ) (u : ↥TSet), 3 ≤ n' ∧ u ∈ st.dom ∧ g.1 = aMap n' u.1
              · rcases ham' with ⟨n', u, hn3', huD, hgu⟩
                have hyG0 : (tSuccZ 0 yG).1 = aMap n' (st.map u).1 := by
                  rw [tSuccZ_zero]; exact hyG_aMap n' u hn3' huD hgu
                exact bPair_shift_unique_rMap_aMap (by omega) hyG_shift hyG0
              · exact hfresh_g ⟨hbp, hrm', ham'⟩
        · have hw_eq : w = tSuccZ r ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ := Subtype.ext hwam
          have ham_dom : (⟨aMap n v.1, aMap_mem_TSet n v.2⟩ : ↥TSet) ∈ st.dom := by
            have := hdom_succZ (-r) hwD
            rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
          have hmw_am : (st.map ⟨aMap n v.1, aMap_mem_TSet n v.2⟩).1 = aMap n (st.map v).1 :=
            (st.emb.isLTMinusEmbeddingOn.aMap_iff (by omega) hvD ham_dom).mp rfl
          have hyG_eq : yG = tSuccZ r ⟨aMap n (st.map v).1, aMap_mem_TSet n (st.map v).2⟩ := by
            rw [← hweq, hw_eq, hmap_succZ r ham_dom]
            exact congrArg (tSuccZ r) (Subtype.ext hmw_am)
          have hyG_bp : yG.1 = bPair (aMap (n - 1) (st.map v).1) (st.map (tSuccZ r v)).1 := by
            rw [hyG_eq, tSuccZ_aMap_eq r (by omega) (st.map v), hmap_succZ r hvD]
          by_cases hbp : ∃ u₀ ∈ st.dom, ∃ u₁ ∈ st.dom, g.1 = bPair u₀.1 u₁.1
          · rcases hbp with ⟨u₀, hu₀, u₁, hu₁, hgu⟩
            have hpair := hyG_bp.symm.trans (hyG_bPair u₀ u₁ hu₀ hu₁ hgu)
            rw [bPair_inj] at hpair
            have h1 : u₀.1 = aMap (n - 1) v.1 :=
              (st.emb.isLTMinusEmbeddingOn.aMap_iff (by omega) hvD hu₀).mpr hpair.1.symm
            have h2 : u₁ = tSuccZ r v :=
              st.emb.isLTMinusEmbeddingOn.injOn hu₁ (hdom_succZ r hvD) (Subtype.ext hpair.2.symm)
            have hgw : g = w := Subtype.ext (by
              rw [hgu, h1, h2, hwam, tSuccZ_aMap_eq r (by omega) v])
            exact hgD (hgw.symm ▸ hwD)
          · have hyG_shift : (tSuccZ (-r) yG).1 = aMap n (st.map v).1 := by
              rw [hyG_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
            by_cases hrm' : ∃ (m' : ℤ) (u : ↥TSet), u ∈ st.dom ∧ g.1 = rMap m' u.1
            · rcases hrm' with ⟨m', u, huD, hgu⟩
              have hyG0 : (tSuccZ 0 yG).1 = rMap m' (st.map u).1 := by
                rw [tSuccZ_zero]; exact hyG_rMap m' u huD hgu
              exact bPair_shift_unique_rMap_aMap (by omega) hyG0 hyG_shift
            · by_cases ham' : ∃ (n' : ℕ) (u : ↥TSet), 3 ≤ n' ∧ u ∈ st.dom ∧ g.1 = aMap n' u.1
              · rcases ham' with ⟨n', u, hn3', huD, hgu⟩
                have hyG0 : (tSuccZ 0 yG).1 = aMap n' (st.map u).1 := by
                  rw [tSuccZ_zero]; exact hyG_aMap n' u hn3' huD hgu
                obtain ⟨hr0, hn_eq, hvu⟩ :=
                  bPair_shift_unique_aMap_aMap (by omega) (by omega) hyG_shift hyG0
                have hr_zero : r = 0 := by omega
                subst hr_zero; subst hn_eq
                have hv_eq : v = u := st.emb.isLTMinusEmbeddingOn.injOn hvD huD hvu
                have hgw : g = w := Subtype.ext (by rw [hgu, hwam, tSuccZ_zero, hv_eq])
                exact hgD (hgw.symm ▸ hwD)
              · exact hfresh_g ⟨hbp, hrm', ham'⟩
        · exact hyG_not_dConst n m ((congrArg Subtype.val hweq.symm).trans hdw)
    rintro w (hwD | ⟨r, rfl⟩) v (hvD | ⟨s, rfl⟩) heq
    · rw [hmap'_old hwD, hmap'_old hvD] at heq
      exact st.emb.isLTMinusEmbeddingOn.injOn hwD hvD heq
    · rw [hmap'_old hwD, hmap'_orb s] at heq
      have hsh : st.map (tSuccZ (-s) w) = yG := by
        rw [hmap_succZ (-s) hwD, heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
      exact absurd hsh (hnot_eq_yG _ (hdom_succZ (-s) hwD))
    · rw [hmap'_orb r, hmap'_old hvD] at heq
      have hsh : st.map (tSuccZ (-r) v) = yG := by
        rw [hmap_succZ (-r) hvD, ← heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
      exact absurd hsh (hnot_eq_yG _ (hdom_succZ (-r) hvD))
    · rw [hmap'_orb r, hmap'_orb s] at heq
      rw [tSuccZ_injective_exponent yG heq]
  -- 8. Backward preservation of bPair (`cantor_robinson.tex`, lines 3321–3461).
  have hbuild_rk : ∀ w ∈ dom', rk' w ≠ 0 →
      (∃ w₀ ∈ dom', ∃ w₁ ∈ dom', rk' w₀ < rk' w ∧ rk' w₁ < rk' w ∧ w.1 = bPair w₀.1 w₁.1) ∨
      (∃ (r m : ℤ) (h : ↥TSet), h ∈ st.dom ∧
        w.1 = (tSuccZ r ⟨rMap m h.1, rMap_mem_TSet m h.2⟩).1) ∨
      (∃ (r : ℤ) (n : ℕ) (h : ↥TSet), 3 ≤ n ∧ h ∈ st.dom ∧
        w.1 = (tSuccZ r ⟨aMap n h.1, aMap_mem_TSet n h.2⟩).1) ∨
      (∃ (n : ℕ) (m : ℤ), (map' w).1 = dConst n m) := by
    intro w hw hw0
    rcases hw with hwOld | ⟨r, rfl⟩
    · simp only [rk', hwOld, ↓reduceIte] at hw0
      rcases st.fresh_or_built w hwOld (Nat.pos_of_ne_zero hw0) with
        hd | ⟨w₀, hw₀, w₁, hw₁, h0, h1, heq⟩ | ⟨r, m, h, hh, _, heq⟩ |
        ⟨r, n, h, hn3, hh, _, heq⟩ | ⟨n, m, _, hdw, _⟩
      · rw [isDZero_def] at hd; rcases hd with ⟨m₀, hm₀⟩
        exact Or.inr (Or.inr (Or.inr ⟨0, m₀, by rw [hmap'_old hwOld, st.good.fixes_dZero hwOld
          (by rw [isDZero_def]; exact ⟨m₀, hm₀⟩), hm₀]⟩))
      · refine Or.inl ⟨w₀, Or.inl hw₀, w₁, Or.inl hw₁, ?_, ?_, heq⟩ <;>
          simp only [rk', hwOld, hw₀, hw₁, ↓reduceIte] <;> assumption
      · exact Or.inr (Or.inl ⟨r, m, h, hh, heq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r, n, h, hn3, hh, heq⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨n, m, by rw [hmap'_old hwOld, hdw]⟩))
    · have hnotOld : tSuccZ r g ∉ st.dom := horb_disj _ ⟨r, rfl⟩
      by_cases hDg : IsDZero g
      · have hd_rg := (isDZero_tSuccZ_iff r g).mpr hDg
        rw [isDZero_def] at hd_rg; rcases hd_rg with ⟨m₀, hm₀⟩
        exact Or.inr (Or.inr (Or.inr ⟨0, m₀, by rw [hmap'_orb r, hyG_dZero hDg, hm₀]⟩))
      · by_cases hbp_g : ∃ w₀ ∈ st.dom, ∃ w₁ ∈ st.dom, g.1 = bPair w₀.1 w₁.1
        · rcases hbp_g with ⟨w₀, hw₀, w₁, hw₁, hge⟩
          have hw₁' : tSuccZ r w₁ ∈ st.dom := hdom_succZ r hw₁
          refine Or.inl ⟨w₀, Or.inl hw₀, tSuccZ r w₁, Or.inl hw₁', ?_, ?_, ?_⟩
          · simp only [rk', hw₀, hnotOld, ↓reduceIte]; exact Nat.lt_succ_of_le (st.rk_le w₀ hw₀)
          · simp only [rk', hw₁', hnotOld, ↓reduceIte]; exact Nat.lt_succ_of_le (st.rk_le _ hw₁')
          · have hg_eq : g = ⟨bPair w₀.1 w₁.1, bPair_mem_TSet w₀.2 w₁.2⟩ := Subtype.ext hge
            rw [hg_eq, tSuccZ_bPair]
        · by_cases hrm_g : ∃ (m : ℤ) (h : ↥TSet), h ∈ st.dom ∧ g.1 = rMap m h.1
          · rcases hrm_g with ⟨m, h, hh, hge⟩
            exact Or.inr (Or.inl ⟨r, m, h, hh, by
              have hg_eq : g = ⟨rMap m h.1, rMap_mem_TSet m h.2⟩ := Subtype.ext hge; rw [hg_eq]⟩)
          · by_cases ham_g : ∃ (n : ℕ) (h : ↥TSet), 3 ≤ n ∧ h ∈ st.dom ∧ g.1 = aMap n h.1
            · rcases ham_g with ⟨n, h, hn3, hh, hge⟩
              exact Or.inr (Or.inr (Or.inl ⟨r, n, h, hn3, hh, by
                have hg_eq : g = ⟨aMap n h.1, aMap_mem_TSet n h.2⟩ := Subtype.ext hge; rw [hg_eq]⟩))
            · refine Or.inr (Or.inr (Or.inr ⟨qStar, tChi g + r, ?_⟩))
              rw [hmap'_orb r, hyG_fresh hDg hbp_g hrm_g ham_g, tSuccZ_dConst]
  have hbPair_back : ∀ {u v w : ↥TSet}, u ∈ dom' → v ∈ dom' → w ∈ dom' →
      (map' w).1 = bPair (map' u).1 (map' v).1 → w.1 = bPair u.1 v.1 := by
    intro u v w hu hv hw hbp
    by_cases hwBase : w ∈ wSet (k + d) X
    · have hwOld : w ∈ st.dom := st.base_sub ⟨hdom'_sub_W hw, hwBase⟩
      have hmwF : map' w = F w :=
        (hmap'_old hwOld).trans (st.agree_base w ⟨hdom'_sub_W hw, hwBase⟩)
      have hlt_u : tPrec (map' u) (F w) := by
        have := tPrec_left_of_bPair (map' u) (map' v)
        rwa [show (⟨bPair (map' u).1 (map' v).1, _⟩ : ↥TSet) = F w from
          Subtype.ext (hbp.symm.trans (congrArg Subtype.val hmwF))] at this
      have hlt_v : tPrec (map' v) (F w) := by
        have := tPrec_right_of_bPair (map' u) (map' v)
        rwa [show (⟨bPair (map' u).1 (map' v).1, _⟩ : ↥TSet) = F w from
          Subtype.ext (hbp.symm.trans (congrArg Subtype.val hmwF))] at this
      obtain ⟨hu_cl, huL⟩ := hdom'_eq_L (by omega) hL_bp hL_am hL_rm hL_ag hL_d0 u hu
        (no_fresh_of_tPrec_image hwBase hlt_u)
      obtain ⟨hv_cl, hvL⟩ := hdom'_eq_L (by omega) hL_bp hL_am hL_rm hL_ag hL_d0 v hv
        (no_fresh_of_tPrec_image hwBase hlt_v)
      have huM1 : u ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) :=
        clSet_mono_left (by have := hrk'_le u hu; omega) _ hu_cl
      have hvM1 : v ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) :=
        clSet_mono_left (by have := hrk'_le v hv; omega) _ hv_cl
      let p : ↥TSet := ⟨bPair u.1 v.1, bPair_mem_TSet u.2 v.2⟩
      have hpM : p ∈ clSet M (wSet (k + d) X ∪ dZeroSet) := by
        have := bPair_mem_clSet huM1 hvM1
        rwa [Nat.sub_add_cancel hM1] at this
      have hwM : w ∈ clSet M (wSet (k + d) X ∪ dZeroSet) := subset_clSet M _ (Or.inl hwBase)
      have hLp : (L p).1 = bPair (L u).1 (L v).1 := hL_bp u v p huM1 hvM1 hpM rfl
      have hLeq : L p = L w :=
        Subtype.ext (by rw [hLp, ← huL, ← hvL, ← hbp, hmwF, hL_ag w hwBase])
      exact (congrArg Subtype.val (hL_inj hpM hwM hLeq)).symm
    · have hrkw_ne : rk' w ≠ 0 := by
        intro h0
        by_cases hwOld : w ∈ st.dom
        · simp only [rk', hwOld, ↓reduceIte] at h0
          exact hwBase ((st.rk_zero_iff w hwOld).mp h0).2
        · simp only [rk', hwOld, ↓reduceIte] at h0; omega
      have hback_rMap_old : ∀ (m' : ℤ) {h : ↥TSet}, h ∈ st.dom →
          (map' u).1 = rMap m' (st.map h).1 → u.1 = rMap m' h.1 := by
        intro m' h hh hmu
        rcases hu with huOld | ⟨s, rfl⟩
        · rw [hmap'_old huOld] at hmu
          exact (st.emb.isLTMinusEmbeddingOn.rMap_iff m' hh huOld).mpr hmu
        · rw [hmap'_orb s] at hmu
          have hy_sh : (tSuccZ s yG).1 = rMap m' (st.map h).1 := hmu
          by_cases hDg : IsDZero g
          · rw [hyG_dZero hDg] at hy_sh
            have hd := (isDZero_tSuccZ_iff s g).mpr hDg
            rw [isDZero_def] at hd; rcases hd with ⟨c, hc⟩
            exact absurd (hc.symm.trans hy_sh) (dConst_ne_rMap 0 c m' _)
          · by_cases hrm_g : ∃ (m'' : ℤ) (u' : ↥TSet), u' ∈ st.dom ∧ g.1 = rMap m'' u'.1
            · rcases hrm_g with ⟨m'', u', hu'D, hgu'⟩
              have hy0 : (tSuccZ 0 yG).1 = rMap m'' (st.map u').1 := by
                rw [tSuccZ_zero]; exact hyG_rMap m'' u' hu'D hgu'
              obtain ⟨hs0, hm_eq, hhu⟩ := bPair_shift_unique_rMap_rMap hy_sh hy0
              subst hs0; subst hm_eq
              have h_eq : h = u' := st.emb.isLTMinusEmbeddingOn.injOn hh hu'D hhu
              rw [tSuccZ_zero, hgu', h_eq]
            · by_cases ham_g : ∃ (n'' : ℕ) (u' : ↥TSet), 3 ≤ n'' ∧ u' ∈ st.dom ∧ g.1 = aMap n'' u'.1
              · rcases ham_g with ⟨n'', u', hn3'', hu'D, hgu'⟩
                have hy0 : (tSuccZ 0 yG).1 = aMap n'' (st.map u').1 := by
                  rw [tSuccZ_zero]; exact hyG_aMap n'' u' hn3'' hu'D hgu'
                exact absurd (bPair_shift_unique_rMap_aMap (by omega) hy_sh hy0) False.elim
              · by_cases hbp_g : ∃ u₀ ∈ st.dom, ∃ u₁ ∈ st.dom, g.1 = bPair u₀.1 u₁.1
                · rcases hbp_g with ⟨u₀, hu₀, u₁, hu₁, hgu⟩
                  have hsy : (tSuccZ s yG).1 = bPair (st.map u₀).1 (st.map (tSuccZ s u₁)).1 := by
                    have hy_eq : yG = ⟨bPair (st.map u₀).1 (st.map u₁).1,
                        bPair_mem_TSet (st.map u₀).2 (st.map u₁).2⟩ :=
                      Subtype.ext (hyG_bPair u₀ u₁ hu₀ hu₁ hgu)
                    rw [hy_eq, tSuccZ_bPair, hmap_succZ s hu₁]
                  have hpair := hsy.symm.trans hy_sh
                  rw [rMap_eq_bPair, bPair_inj] at hpair
                  have hu₁_eq : tSuccZ s u₁ = h :=
                    st.emb.isLTMinusEmbeddingOn.injOn (hdom_succZ s hu₁) hh (Subtype.ext hpair.2)
                  have hu₀_eq : u₀.1 = rMap (m' - 1) h.1 :=
                    (st.emb.isLTMinusEmbeddingOn.rMap_iff (m' - 1) hh hu₀).mpr hpair.1
                  have hsg : (tSuccZ s g).1 = bPair u₀.1 (tSuccZ s u₁).1 := by
                    have hg_eq : g = ⟨bPair u₀.1 u₁.1, bPair_mem_TSet u₀.2 u₁.2⟩ := Subtype.ext hgu
                    rw [hg_eq, tSuccZ_bPair]
                  rw [hsg, hu₀_eq, hu₁_eq, ← rMap_eq_bPair]
                · rw [hyG_fresh hDg hbp_g hrm_g ham_g, tSuccZ_dConst] at hy_sh
                  exact absurd hy_sh (dConst_ne_rMap qStar _ m' _)
      have hback_aMap_old : ∀ (n' : ℕ), 1 ≤ n' → ∀ {h : ↥TSet}, h ∈ st.dom →
          (map' u).1 = aMap n' (st.map h).1 → u.1 = aMap n' h.1 := by
        intro n' hn1 h hh hmu
        obtain rfl | hn2 : n' = 1 ∨ 2 ≤ n' := by omega
        · rw [aMap_one] at hmu ⊢
          exact congrArg Subtype.val
            (hmap'_inj hu (Or.inl hh)
              (Subtype.ext (hmu.trans (congrArg Subtype.val (hmap'_old hh).symm))))
        · rcases hu with huOld | ⟨s, rfl⟩
          · rw [hmap'_old huOld] at hmu
            exact (st.emb.isLTMinusEmbeddingOn.aMap_iff hn2 hh huOld).mpr hmu
          · rw [hmap'_orb s] at hmu
            have hy_sh : (tSuccZ s yG).1 = aMap n' (st.map h).1 := hmu
            by_cases hDg : IsDZero g
            · rw [hyG_dZero hDg] at hy_sh
              have hd := (isDZero_tSuccZ_iff s g).mpr hDg
              rw [isDZero_def] at hd; rcases hd with ⟨c, hc⟩
              exact absurd (hc.symm.trans hy_sh) (dConst_ne_aMap 0 c hn2 _)
            · by_cases hrm_g : ∃ (m'' : ℤ) (u' : ↥TSet), u' ∈ st.dom ∧ g.1 = rMap m'' u'.1
              · rcases hrm_g with ⟨m'', u', hu'D, hgu'⟩
                have hy0 : (tSuccZ 0 yG).1 = rMap m'' (st.map u').1 := by
                  rw [tSuccZ_zero]; exact hyG_rMap m'' u' hu'D hgu'
                exact absurd (bPair_shift_unique_rMap_aMap hn2 hy0 hy_sh) False.elim
              · by_cases ham_g : ∃ (n'' : ℕ) (u' : ↥TSet), 3 ≤ n'' ∧ u' ∈ st.dom ∧
                    g.1 = aMap n'' u'.1
                · rcases ham_g with ⟨n'', u', hn3'', hu'D, hgu'⟩
                  have hy0 : (tSuccZ 0 yG).1 = aMap n'' (st.map u').1 := by
                    rw [tSuccZ_zero]; exact hyG_aMap n'' u' hn3'' hu'D hgu'
                  obtain ⟨hs0, hn_eq, hhu⟩ :=
                    bPair_shift_unique_aMap_aMap hn2 (by omega) hy_sh hy0
                  subst hs0; subst hn_eq
                  have h_eq : h = u' := st.emb.isLTMinusEmbeddingOn.injOn hh hu'D hhu
                  rw [tSuccZ_zero, hgu', h_eq]
                · by_cases hbp_g : ∃ u₀ ∈ st.dom, ∃ u₁ ∈ st.dom, g.1 = bPair u₀.1 u₁.1
                  · rcases hbp_g with ⟨u₀, hu₀, u₁, hu₁, hgu⟩
                    have hsy : (tSuccZ s yG).1 = bPair (st.map u₀).1 (st.map (tSuccZ s u₁)).1 := by
                      have hy_eq : yG = ⟨bPair (st.map u₀).1 (st.map u₁).1,
                          bPair_mem_TSet (st.map u₀).2 (st.map u₁).2⟩ :=
                        Subtype.ext (hyG_bPair u₀ u₁ hu₀ hu₁ hgu)
                      rw [hy_eq, tSuccZ_bPair, hmap_succZ s hu₁]
                    have hpair := hsy.symm.trans hy_sh
                    rw [aMap_eq_bPair hn2, bPair_inj] at hpair
                    have hu₁_eq : tSuccZ s u₁ = h :=
                      st.emb.isLTMinusEmbeddingOn.injOn (hdom_succZ s hu₁) hh (Subtype.ext hpair.2)
                    have hu₀_eq : u₀.1 = aMap (n' - 1) h.1 := by
                      rcases Nat.lt_or_eq_of_le hn2 with hn3 | rfl
                      · exact (st.emb.isLTMinusEmbeddingOn.aMap_iff (by omega) hh hu₀).mpr hpair.1
                      · rw [show (2 : ℕ) - 1 = 1 from rfl, aMap_one] at hpair ⊢
                        exact congrArg Subtype.val
                          (st.emb.isLTMinusEmbeddingOn.injOn hu₀ hh (Subtype.ext hpair.1))
                    have hsg : (tSuccZ s g).1 = bPair u₀.1 (tSuccZ s u₁).1 := by
                      have hg_eq : g = ⟨bPair u₀.1 u₁.1, bPair_mem_TSet u₀.2 u₁.2⟩ :=
                        Subtype.ext hgu
                      rw [hg_eq, tSuccZ_bPair]
                    rw [hsg, hu₀_eq, hu₁_eq, ← aMap_eq_bPair hn2]
                  · rw [hyG_fresh hDg hbp_g hrm_g ham_g, tSuccZ_dConst] at hy_sh
                    exact absurd hy_sh (dConst_ne_aMap qStar _ hn2 _)
      rcases hbuild_rk w hw hrkw_ne with ⟨w₀, hw₀, w₁, hw₁, _, _, hwbp⟩ |
          ⟨r, m, h, hhD, hwrm⟩ | ⟨r, n, h, hn3, hhD, hwam⟩ | ⟨n₀, m₀, hdw⟩
      · have hmw := hhom_bPair hw₀ hw₁ hw hwbp
        have hpair := hmw.symm.trans hbp
        rw [bPair_inj] at hpair
        have h0 := hmap'_inj hw₀ hu (Subtype.ext hpair.1)
        have h1 := hmap'_inj hw₁ hv (Subtype.ext hpair.2)
        rw [hwbp, h0, h1]
      · have hw_eq : w = tSuccZ r ⟨rMap m h.1, rMap_mem_TSet m h.2⟩ := Subtype.ext hwrm
        have hrm_dom : (⟨rMap m h.1, rMap_mem_TSet m h.2⟩ : ↥TSet) ∈ dom' := by
          have := hdom'_succZ (-r) hw
          rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
        have hmw_rm : (map' ⟨rMap m h.1, rMap_mem_TSet m h.2⟩).1 = rMap m (st.map h).1 := by
          rw [← hmap'_old hhD]
          exact hhom_rMap (Or.inl hhD) hrm_dom rfl
        have hmw : (map' w).1 = bPair (rMap (m - 1) (st.map h).1) (tSuccZ r (st.map h)).1 := by
          rw [hw_eq, hmap'_succZ r hrm_dom]
          have heq : map' ⟨rMap m h.1, rMap_mem_TSet m h.2⟩ =
              ⟨rMap m (st.map h).1, rMap_mem_TSet m (st.map h).2⟩ := Subtype.ext hmw_rm
          rw [heq, tSuccZ_rMap_eq r m (st.map h)]
        have hpair := hmw.symm.trans hbp
        rw [bPair_inj] at hpair
        have hv_eq : tSuccZ r h = v := hmap'_inj (Or.inl (hdom_succZ r hhD)) hv
          (Subtype.ext (by rw [hmap'_old (hdom_succZ r hhD), hmap_succZ r hhD, hpair.2]))
        have hu_eq : u.1 = rMap (m - 1) h.1 := hback_rMap_old (m - 1) hhD hpair.1.symm
        rw [hwrm, tSuccZ_rMap_eq r m h, ← hu_eq, hv_eq]
      · have hw_eq : w = tSuccZ r ⟨aMap n h.1, aMap_mem_TSet n h.2⟩ := Subtype.ext hwam
        have ham_dom : (⟨aMap n h.1, aMap_mem_TSet n h.2⟩ : ↥TSet) ∈ dom' := by
          have := hdom'_succZ (-r) hw
          rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
        have hmw_am : (map' ⟨aMap n h.1, aMap_mem_TSet n h.2⟩).1 = aMap n (st.map h).1 := by
          rw [← hmap'_old hhD]
          exact hhom_aMap (by omega) (Or.inl hhD) ham_dom rfl
        have hmw : (map' w).1 = bPair (aMap (n - 1) (st.map h).1) (tSuccZ r (st.map h)).1 := by
          rw [hw_eq, hmap'_succZ r ham_dom]
          have heq : map' ⟨aMap n h.1, aMap_mem_TSet n h.2⟩ =
              ⟨aMap n (st.map h).1, aMap_mem_TSet n (st.map h).2⟩ := Subtype.ext hmw_am
          rw [heq, tSuccZ_aMap_eq r (by omega) (st.map h)]
        have hpair := hmw.symm.trans hbp
        rw [bPair_inj] at hpair
        have hv_eq : tSuccZ r h = v := hmap'_inj (Or.inl (hdom_succZ r hhD)) hv
          (Subtype.ext (by rw [hmap'_old (hdom_succZ r hhD), hmap_succZ r hhD, hpair.2]))
        have hu_eq : u.1 = aMap (n - 1) h.1 := hback_aMap_old (n - 1) (by omega) hhD hpair.1.symm
        rw [hwam, tSuccZ_aMap_eq r (by omega) h, ← hu_eq, hv_eq]
      · exact absurd (hdw.symm.trans hbp) (dConst_ne_bPair n₀ m₀ _ _)
  -- 9. Backward preservation of rMap and aMap (`cantor_robinson.tex`, lines 3470–3582).
  have hM1_pos : 1 ≤ M - 1 := by omega
  have hkd1M1 : k + d + 1 + (M - 1) = k + N := by omega
  obtain ⟨L₁, _, hL₁_inj, _, hL₁_bp, hL₁_am, hL₁_rm, hL₁_ag, hL₁_d0⟩ :=
    nthClosureLemma (k := k + d + 1) (N := M - 1) hM1_pos
      (hkd1M1 ▸ hgoodF) (hkd1M1 ▸ hF.isLTMinusEmbeddingOn)
      (fun r hr w hw y₀ y₁ hp ↦ hreflect r (by omega) w hw y₀ y₁ hp)
  rw [wSet_insert_dZeroElem] at hL₁_inj hL₁_bp hL₁_am hL₁_rm
  have hsub_Y : wSet (k + d) X ∪ dZeroSet ⊆ wSet (k + d + 1) X ∪ dZeroSet :=
    Set.union_subset_union_left _ (wSet_mono_left (Nat.le_succ _) X)
  have hL₁_bp0 : ∀ u v w : ↥TSet,
      u ∈ clSet (M - 1 - 1) (wSet (k + d) X ∪ dZeroSet) →
      v ∈ clSet (M - 1 - 1) (wSet (k + d) X ∪ dZeroSet) →
      w ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) → w.1 = bPair u.1 v.1 →
      (L₁ w).1 = bPair (L₁ u).1 (L₁ v).1 := fun u v w hu hv hw ↦
    hL₁_bp u v w (clSet_mono_right _ hsub_Y hu) (clSet_mono_right _ hsub_Y hv)
      (clSet_mono_right _ hsub_Y hw)
  have hL₁_am0 : ∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet,
      u ∈ clSet (M - 1 - 1) (wSet (k + d) X ∪ dZeroSet) →
      w ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) → w.1 = aMap n u.1 →
      (L₁ w).1 = aMap n (L₁ u).1 := fun n hn u w hu hw ↦
    hL₁_am n hn u w (clSet_mono_right _ hsub_Y hu) (clSet_mono_right _ hsub_Y hw)
  have hL₁_rm0 : ∀ (m : ℤ) (u w : ↥TSet),
      u ∈ clSet (M - 1 - 1) (wSet (k + d) X ∪ dZeroSet) →
      w ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) → w.1 = rMap m u.1 →
      (L₁ w).1 = rMap m (L₁ u).1 := fun m u w hu hw ↦
    hL₁_rm m u w (clSet_mono_right _ hsub_Y hu) (clSet_mono_right _ hsub_Y hw)
  have hL₁_ag0 : ∀ w ∈ wSet (k + d) X, L₁ w = F w := fun w hw ↦
    hL₁_ag w (wSet_mono_left (Nat.le_succ _) X hw)
  have hbase_rMap_aMap : ∀ {v w : ↥TSet}, v ∈ dom' → w ∈ wSet (k + d) X →
      (∀ (m : ℤ), (F w).1 = rMap m (map' v).1 → w.1 = rMap m v.1) ∧
      (∀ (n : ℕ), 2 ≤ n → (F w).1 = aMap n (map' v).1 → w.1 = aMap n v.1) := by
    intro v w hv hwBase
    have hw_top : w ∈ wSet (k + N) X := wSet_mono_left (by omega) X hwBase
    have hv_eq_of_tPrec : ∀ {u : ↥TSet}, u ∈ wSet (k + d + 1) X → map' v = F u →
        tPrec (map' v) (F w) → v = u := by
      intro u hu1 hvu hlt
      obtain ⟨hv_cl, hvL₁⟩ := hdom'_eq_L (M' := M - 1) (by omega) hL₁_bp0 hL₁_am0 hL₁_rm0
        hL₁_ag0 hL₁_d0 v hv (no_fresh_of_tPrec_image hwBase hlt)
      have hv_M1 : v ∈ clSet (M - 1) (wSet (k + d + 1) X ∪ dZeroSet) :=
        clSet_mono_right (M - 1) hsub_Y
          (clSet_mono_left (by have := hrk'_le v hv; omega) _ hv_cl)
      have hu_M1 : u ∈ clSet (M - 1) (wSet (k + d + 1) X ∪ dZeroSet) :=
        subset_clSet (M - 1) _ (Or.inl hu1)
      exact hL₁_inj hv_M1 hu_M1 (by rw [← hvL₁, hvu, hL₁_ag u hu1])
    refine ⟨fun m hrm ↦ ?_, fun n hn2 ham ↦ ?_⟩
    · have hpair : (F w).1 = bPair (rMap (m - 1) (map' v).1) (map' v).1 :=
        hrm.trans (rMap_eq_bPair m (map' v).1)
      obtain ⟨_, ⟨u, hu1, huF⟩⟩ := hreflect (k + d) (by omega) w hwBase
        ⟨rMap (m - 1) (map' v).1, rMap_mem_TSet (m - 1) (map' v).2⟩ (map' v) hpair
      have hlt : tPrec (map' v) (F w) := by
        have := tPrec_of_rMap m (map' v)
        rwa [show (⟨rMap m (map' v).1, _⟩ : ↥TSet) = F w from Subtype.ext hrm.symm] at this
      have hvu := hv_eq_of_tPrec hu1 huF.symm hlt
      subst hvu
      exact (hF.isLTMinusEmbeddingOn.rMap_iff m (wSet_mono_left (by omega) X hu1) hw_top).mpr
        (by rw [hrm, huF])
    · have hpair : (F w).1 = bPair (aMap (n - 1) (map' v).1) (map' v).1 :=
        ham.trans (aMap_eq_bPair hn2 (map' v).1)
      obtain ⟨_, ⟨u, hu1, huF⟩⟩ := hreflect (k + d) (by omega) w hwBase
        ⟨aMap (n - 1) (map' v).1, aMap_mem_TSet (n - 1) (map' v).2⟩ (map' v) hpair
      have hlt : tPrec (map' v) (F w) := by
        have := tPrec_of_aMap hn2 (map' v)
        rwa [show (⟨aMap n (map' v).1, _⟩ : ↥TSet) = F w from Subtype.ext ham.symm] at this
      have hvu := hv_eq_of_tPrec hu1 huF.symm hlt
      subst hvu
      exact (hF.isLTMinusEmbeddingOn.aMap_iff hn2 (wSet_mono_left (by omega) X hu1) hw_top).mpr
        (by rw [ham, huF])
  have hback_ra : ∀ R : ℕ, ∀ w ∈ dom', rk' w ≤ R → ∀ v ∈ dom',
      (∀ (m : ℤ), (map' w).1 = rMap m (map' v).1 → w.1 = rMap m v.1) ∧
      (∀ (n : ℕ), 2 ≤ n → (map' w).1 = aMap n (map' v).1 → w.1 = aMap n v.1) := by
    intro R
    induction R with
    | zero =>
      intro w hw hrk v hv
      have hwOld : w ∈ st.dom := by
        by_contra h
        simp only [rk', h, ↓reduceIte] at hrk; omega
      simp only [rk', hwOld, ↓reduceIte] at hrk
      have hwBase : w ∈ wSet (k + d) X :=
        ((st.rk_zero_iff w hwOld).mp (Nat.eq_zero_of_le_zero hrk)).2
      have hmwF : map' w = F w :=
        (hmap'_old hwOld).trans (st.agree_base w ⟨hdom'_sub_W hw, hwBase⟩)
      rw [hmwF]
      exact hbase_rMap_aMap hv hwBase
    | succ R ih =>
      intro w hw hrk v hv
      by_cases hw0 : rk' w = 0
      · exact ih w hw (by omega) v hv
      have hrm_shift : ∀ {r m' : ℤ} {h : ↥TSet}, h ∈ st.dom →
          w.1 = (tSuccZ r ⟨rMap m' h.1, rMap_mem_TSet m' h.2⟩).1 →
          (tSuccZ (-r) (map' w)).1 = rMap m' (st.map h).1 := by
        intro r m' h hhD hwrm
        have hw_eq : w = tSuccZ r ⟨rMap m' h.1, rMap_mem_TSet m' h.2⟩ := Subtype.ext hwrm
        have hrm_dom : (⟨rMap m' h.1, rMap_mem_TSet m' h.2⟩ : ↥TSet) ∈ dom' := by
          have := hdom'_succZ (-r) hw
          rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
        have hmw_rm : (map' ⟨rMap m' h.1, rMap_mem_TSet m' h.2⟩).1 = rMap m' (st.map h).1 := by
          rw [← hmap'_old hhD]; exact hhom_rMap (Or.inl hhD) hrm_dom rfl
        rw [hw_eq, hmap'_succZ r hrm_dom, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero, hmw_rm]
      have ham_shift : ∀ {r : ℤ} {n' : ℕ} {h : ↥TSet}, 3 ≤ n' → h ∈ st.dom →
          w.1 = (tSuccZ r ⟨aMap n' h.1, aMap_mem_TSet n' h.2⟩).1 →
          (tSuccZ (-r) (map' w)).1 = aMap n' (st.map h).1 := by
        intro r n' h hn3' hhD hwam
        have hw_eq : w = tSuccZ r ⟨aMap n' h.1, aMap_mem_TSet n' h.2⟩ := Subtype.ext hwam
        have ham_dom : (⟨aMap n' h.1, aMap_mem_TSet n' h.2⟩ : ↥TSet) ∈ dom' := by
          have := hdom'_succZ (-r) hw
          rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
        have hmw_am : (map' ⟨aMap n' h.1, aMap_mem_TSet n' h.2⟩).1 = aMap n' (st.map h).1 := by
          rw [← hmap'_old hhD]; exact hhom_aMap (by omega) (Or.inl hhD) ham_dom rfl
        rw [hw_eq, hmap'_succZ r ham_dom, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero, hmw_am]
      refine ⟨fun m hrm ↦ ?_, fun n hn2 ham ↦ ?_⟩
      · rcases hbuild_rk w hw hw0 with ⟨w₀, hw₀, w₁, hw₁, hr0, _, hwbp⟩ |
          ⟨r, m', h, hhD, hwrm⟩ | ⟨r, n', h, hn3', hhD, hwam⟩ | ⟨n₀, m₀, hdw⟩
        · have hpair := (hhom_bPair hw₀ hw₁ hw hwbp).symm.trans hrm
          rw [rMap_eq_bPair, bPair_inj] at hpair
          have hw₁_eq : w₁ = v := hmap'_inj hw₁ hv (Subtype.ext hpair.2)
          have hw₀_eq : w₀.1 = rMap (m - 1) v.1 := (ih w₀ hw₀ (by omega) v hv).1 (m - 1) hpair.1
          rw [hwbp, hw₀_eq, hw₁_eq, ← rMap_eq_bPair]
        · have hsh₂ : (tSuccZ 0 (map' w)).1 = rMap m (map' v).1 := by rw [tSuccZ_zero]; exact hrm
          obtain ⟨hr0, hm_eq, hhv⟩ := bPair_shift_unique_rMap_rMap (hrm_shift hhD hwrm) hsh₂
          have hr_zero : r = 0 := by omega
          subst hr_zero; subst hm_eq
          have h_eq : h = v := hmap'_inj (Or.inl hhD) hv (by rw [hmap'_old hhD]; exact hhv)
          rw [hwrm, tSuccZ_zero, h_eq]
        · have hsh₂ : (tSuccZ 0 (map' w)).1 = rMap m (map' v).1 := by rw [tSuccZ_zero]; exact hrm
          exact absurd (bPair_shift_unique_rMap_aMap (by omega) hsh₂ (ham_shift hn3' hhD hwam))
            False.elim
        · exact absurd (hdw.symm.trans hrm) (dConst_ne_rMap n₀ m₀ m _)
      · obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
        · rw [aMap_two] at ham ⊢
          exact hbPair_back hv hv hw ham
        · rcases hbuild_rk w hw hw0 with ⟨w₀, hw₀, w₁, hw₁, hr0, _, hwbp⟩ |
            ⟨r, m', h, hhD, hwrm⟩ | ⟨r, n', h, hn3', hhD, hwam⟩ | ⟨n₀, m₀, hdw⟩
          · have hpair := (hhom_bPair hw₀ hw₁ hw hwbp).symm.trans ham
            rw [aMap_eq_bPair (by omega), bPair_inj] at hpair
            have hw₁_eq : w₁ = v := hmap'_inj hw₁ hv (Subtype.ext hpair.2)
            have hw₀_eq : w₀.1 = aMap (n - 1) v.1 :=
              (ih w₀ hw₀ (by omega) v hv).2 (n - 1) (by omega) hpair.1
            rw [hwbp, hw₀_eq, hw₁_eq, ← aMap_eq_bPair (by omega)]
          · have hsh₂ : (tSuccZ 0 (map' w)).1 = aMap n (map' v).1 := by rw [tSuccZ_zero]; exact ham
            exact absurd (bPair_shift_unique_rMap_aMap (by omega) (hrm_shift hhD hwrm) hsh₂)
              False.elim
          · have hsh₂ : (tSuccZ 0 (map' w)).1 = aMap n (map' v).1 := by rw [tSuccZ_zero]; exact ham
            obtain ⟨hr0, hn_eq, hhv⟩ :=
              bPair_shift_unique_aMap_aMap (by omega) (by omega) (ham_shift hn3' hhD hwam) hsh₂
            have hr_zero : r = 0 := by omega
            subst hr_zero; subst hn_eq
            have h_eq : h = v := hmap'_inj (Or.inl hhD) hv (by rw [hmap'_old hhD]; exact hhv)
            rw [hwam, tSuccZ_zero, h_eq]
          · exact absurd (hdw.symm.trans ham) (dConst_ne_aMap n₀ m₀ (by omega) _)
  -- 10. Package ExtStage st'.
  have hemb' : IsLTEmbeddingOn dom' map' := by
    rw [isLTEmbeddingOn_iff, isLTMinusEmbeddingOn_iff]
    refine ⟨hmap'_succ, hmap'_inj,
      fun u v w hu hv hw ↦ ⟨hhom_bPair hu hv hw, hbPair_back hu hv hw⟩,
      fun n hn u w hu hw ↦ ⟨hhom_aMap hn hu hw, (hback_ra (rk' w) w hw le_rfl u hu).2 n hn⟩,
      fun m u w hu hw ↦ ⟨hhom_rMap hu hw, (hback_ra (rk' w) w hw le_rfl u hu).1 m⟩⟩
  refine ⟨{
    q := st.q + 1
    dom := dom'
    map := map'
    rk := rk'
    base_sub := st.base_sub.trans Set.subset_union_left
    dom_sub := hdom'_sub_W
    dom_closed_succ := hdom'_closed_succ
    dom_closed_pred := hdom'_closed_pred
    dom_step_down := hdom'_step_down
    agree_base := fun w hw ↦ (hmap'_old (st.base_sub hw)).trans (st.agree_base w hw)
    good := hgood'
    emb := hemb'
    rk_le := hrk'_le
    rk_zero_iff := fun w hw ↦ by
      by_cases h : w ∈ st.dom
      · simp only [rk', h, ↓reduceIte]; exact st.rk_zero_iff w h
      · simp only [rk', h, ↓reduceIte]
        exact ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero _), fun hB ↦ absurd (st.base_sub hB) h⟩
    rk_tSuccZ := fun w hw r ↦ by
      rcases hw with hwOld | ⟨s, rfl⟩
      · have hrOld : tSuccZ r w ∈ st.dom := hdom_succZ r hwOld
        simp only [rk', hwOld, hrOld, ↓reduceIte]; exact st.rk_tSuccZ w hwOld r
      · have h1 : tSuccZ s g ∉ st.dom := horb_disj _ ⟨s, rfl⟩
        have h2 : tSuccZ r (tSuccZ s g) ∉ st.dom := horb_disj _ ⟨r + s, by rw [tSuccZ_add]⟩
        simp only [rk', h1, h2, ↓reduceIte]
    fresh_or_built := fun w hw hrkp ↦ by
      rcases hw with hwOld | ⟨r, rfl⟩
      · simp only [rk', hwOld, ↓reduceIte] at hrkp
        rcases st.fresh_or_built w hwOld hrkp with
          hd | ⟨u, hu, v, hv, hrku, hrkv, heq⟩ | ⟨r, m, v, hv, hrkv, heq⟩ |
          ⟨r, n, v, hn3, hv, hrkv, heq⟩ | ⟨n, m, hn0, hdw, hfr⟩
        · exact Or.inl hd
        · refine Or.inr (Or.inl ⟨u, Or.inl hu, v, Or.inl hv, ?_, ?_, heq⟩) <;>
            simp only [rk', hwOld, hu, hv, ↓reduceIte] <;> assumption
        · refine Or.inr (Or.inr (Or.inl ⟨r, m, v, Or.inl hv, ?_, heq⟩))
          simp only [rk', hwOld, hv, ↓reduceIte]; exact hrkv
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, n, v, hn3, Or.inl hv, ?_, heq⟩)))
          simp only [rk', hwOld, hv, ↓reduceIte]; exact hrkv
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, m, hn0, by rw [hmap'_old hwOld, hdw], hfr⟩)))
      · have hnotOld : tSuccZ r g ∉ st.dom := horb_disj _ ⟨r, rfl⟩
        by_cases hDg : IsDZero g
        · exact Or.inl ((isDZero_tSuccZ_iff r g).mpr hDg)
        · by_cases hbp_g : ∃ u ∈ st.dom, ∃ v ∈ st.dom, g.1 = bPair u.1 v.1
          · rcases hbp_g with ⟨u, hu, v, hv, hge⟩
            have hrv : tSuccZ r v ∈ st.dom := hdom_succZ r hv
            refine Or.inr (Or.inl ⟨u, Or.inl hu, tSuccZ r v, Or.inl hrv, ?_, ?_, ?_⟩)
            · simp only [rk', hu, hnotOld, ↓reduceIte]; exact Nat.lt_succ_of_le (st.rk_le u hu)
            · simp only [rk', hrv, hnotOld, ↓reduceIte]; exact Nat.lt_succ_of_le (st.rk_le _ hrv)
            · have hg_eq : g = ⟨bPair u.1 v.1, bPair_mem_TSet u.2 v.2⟩ := Subtype.ext hge
              rw [hg_eq, tSuccZ_bPair]
          · by_cases hrm_g : ∃ (m : ℤ) (v : ↥TSet), v ∈ st.dom ∧ g.1 = rMap m v.1
            · rcases hrm_g with ⟨m, v, hv, hge⟩
              refine Or.inr (Or.inr (Or.inl ⟨r, m, v, Or.inl hv, ?_, ?_⟩))
              · simp only [rk', hv, hnotOld, ↓reduceIte]; exact Nat.lt_succ_of_le (st.rk_le v hv)
              · have hg_eq : g = ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ := Subtype.ext hge
                rw [hg_eq]
            · by_cases ham_g : ∃ (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ st.dom ∧ g.1 = aMap n v.1
              · rcases ham_g with ⟨n, v, hn3, hv, hge⟩
                refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, n, v, hn3, Or.inl hv, ?_, ?_⟩)))
                · simp only [rk', hv, hnotOld, ↓reduceIte]; exact Nat.lt_succ_of_le (st.rk_le v hv)
                · have hg_eq : g = ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ := Subtype.ext hge
                  rw [hg_eq]
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨qStar, tChi g + r, hqStar_pos, ?_,
                  hqStar_fresh_F⟩)))
                rw [hmap'_orb r, hyG_fresh hDg hbp_g hrm_g ham_g, tSuccZ_dConst]
    orbit_count := fun {S} hScov ↦ by
      obtain ⟨T, hTS, hTcard, hTprop⟩ := st.orbit_count hScov
      obtain ⟨v₀, hv₀S, r₀, hg_eq⟩ := hScov g hgW
      have hv₀_not_old : v₀ ∉ st.dom := fun hv₀D ↦ hgD (hg_eq ▸ hdom_succZ r₀ hv₀D)
      have hv₀_not_T : v₀ ∉ T := fun hv₀T ↦ hv₀_not_old (hTprop v₀ hv₀T).1
      have hv₀_dom' : v₀ ∈ dom' := Or.inr ⟨-r₀, by
        rw [hg_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]⟩
      have hv₀_not_base : v₀ ∉ wSet (k + d) X := fun hv₀B ↦
        hgD (st.base_sub ⟨hgW, hg_eq ▸ tSuccZ_mem_wSet r₀ hv₀B⟩)
      refine ⟨insert v₀ T, Finset.insert_subset hv₀S hTS,
        by rw [Finset.card_insert_of_notMem hv₀_not_T, hTcard], fun v hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact ⟨hv₀_dom', hv₀_not_base⟩
      · exact ⟨Or.inl (hTprop v hvT).1, (hTprop v hvT).2⟩
  }, rfl, ⟨Set.subset_union_left, fun hsub ↦ hgD (hsub (Or.inr (mem_tOrbit_self g)))⟩,
    fun w hw ↦ hmap'_old hw⟩

end Papers.arxiv_2509_15191
