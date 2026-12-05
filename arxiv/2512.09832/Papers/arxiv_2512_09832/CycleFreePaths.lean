module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.CycleFreeWitness

/-!
# Cycle-Free Graph Reduction: Connecting Paths and Non-Designated Vertices

This module completes the existential witness layer for `cfGraphConfig n hn c`:
- `IsPathWitness d n a b ps`: simple `n`-vertex connecting path between `a` and `b`, uniquely
  recovering `canonPathList n hn u v` between `dom u` and `dom v` (`u ≠ v`).
- `symEdge_true_iff_exists_marker_n1` and `symEdge_false_iff_exists_marker_n2`: exact existential
  edge/non-edge recovery from the markers attached to `ps[0]`.
- `isNonDesig d n x`: existential characterization of all non-designated vertices, partitioning
  `ℕ` disjointly with `isDesig d x` on every graph isomorphic to `cfGraphConfig n hn c`.
-/

public section

namespace Papers.arxiv_2512_09832

open FirstOrder SimpleGraph TauCeti TauCeti.RelationalConfiguration

section CycleFreePaths

/-! ### 1. Connecting-path witness `IsPathWitness` and uniqueness -/

/-- Existential witness that `ps` is a simple `n`-vertex path from `a` to `b`. -/
@[expose] def IsPathWitness (d : RelationalConfiguration Language.graph ℕ)
    (n a b : ℕ) (ps : List ℕ) : Prop :=
  ps.length = n ∧ (a :: b :: ps).Nodup ∧
  (∀ (h0 : 0 < ps.length), d.eval (adjAtom a ps[0]) = true) ∧
  (∀ i (hi : i + 1 < n) (h1 : i < ps.length) (h2 : i + 1 < ps.length),
    d.eval (adjAtom ps[i] ps[i + 1]) = true) ∧
  (∀ (hn1 : n - 1 < ps.length), d.eval (adjAtom ps[n - 1] b) = true)

theorem isPathWitness_of_perm_smul {c d : RelationalConfiguration Language.graph ℕ}
    {f : Equiv.Perm ℕ} (hf : f • c = d) (n a b : ℕ) (ps : List ℕ) :
    IsPathWitness c n a b ps ↔ IsPathWitness d n (f a) (f b) (ps.map f) := by
  subst hf
  constructor
  · rintro ⟨hlen, hnd, h0, hstep, hlast⟩
    refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
    · simpa [List.map_cons] using hnd.map f.injective
    · intro h0'; simpa [eval_perm_smul_adjAtom] using h0 (by simpa using h0')
    · intro i hi h1 h2
      simpa [eval_perm_smul_adjAtom] using hstep i hi (by simpa using h1) (by simpa using h2)
    · intro hn1; simpa [eval_perm_smul_adjAtom] using hlast (by simpa using hn1)
  · rintro ⟨hlen, hnd, h0, hstep, hlast⟩
    have hlen' : ps.length = n := by simpa using hlen
    refine ⟨hlen', ?_, ?_, ?_, ?_⟩
    · have hnd' := hnd.map f⁻¹.injective
      simpa [List.map_cons, List.map_map] using hnd'
    · intro hp; have := h0 (by simpa using hp); simpa [eval_perm_smul_adjAtom] using this
    · intro i hi h1 h2
      have := hstep i hi (by simpa using h1) (by simpa using h2)
      simpa [eval_perm_smul_adjAtom] using this
    · intro hn1; have := hlast (by simpa using hn1); simpa [eval_perm_smul_adjAtom] using this

/-- Canonical `n`-vertex path from `dom u` to `dom v` (`u ≠ v`) in `cfGraphConfig n hn c`. -/
@[expose] def canonPathList (n : ℕ) (hn : 4 ≤ n) (u v : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n =>
    cfVertexEquiv n hn (.pairGad (pairIdx u v) ⟨if u < v then i.1 else n - 1 - i.1,
      by rw [cfPairSize_eq]; split_ifs <;> omega⟩)

theorem isPathWitness_iff (d : RelationalConfiguration Language.graph ℕ)
    (n a b : ℕ) (ps : List ℕ) :
    IsPathWitness d n a b ps ↔
      ps.length = n ∧ (a :: b :: ps).Nodup ∧
      (∀ (h0 : 0 < ps.length), d.eval (adjAtom a ps[0]) = true) ∧
      (∀ i, i + 1 < n → ∀ (h1 : i < ps.length) (h2 : i + 1 < ps.length),
        d.eval (adjAtom ps[i] ps[i + 1]) = true) ∧
      (∀ (hn1 : n - 1 < ps.length), d.eval (adjAtom ps[n - 1] b) = true) := Iff.rfl

theorem canonPathList_eq (n : ℕ) (hn : 4 ≤ n) (u v : ℕ) :
    canonPathList n hn u v =
      List.ofFn fun i : Fin n =>
        cfVertexEquiv n hn (.pairGad (pairIdx u v) ⟨if u < v then i.1 else n - 1 - i.1,
          by rw [cfPairSize_eq]; split_ifs <;> omega⟩) := rfl

theorem isPathWitness_canonPath (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) {u v : ℕ} (huv : u ≠ v) :
    IsPathWitness (cfGraphConfig n hn c) n (3 * u) (3 * v) (canonPathList n hn u v) := by
  let e := cfVertexEquiv n hn
  refine ⟨by simp [canonPathList], ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · simp only [canonPathList, List.mem_cons, List.mem_ofFn, not_or, not_exists]
      refine ⟨by omega, fun i h => ?_⟩
      have h' := congrArg e.symm h
      rw [e.symm_apply_apply, cfVertexEquiv_symm_mul3] at h'; cases h'
    · simp only [canonPathList, List.mem_ofFn, not_exists]
      intro i h
      have h' := congrArg e.symm h
      rw [e.symm_apply_apply, cfVertexEquiv_symm_mul3] at h'; cases h'
    · dsimp only [canonPathList]
      rw [List.nodup_ofFn]
      intro i j hij
      have h1 := e.injective hij
      injection h1 with _ hfin
      have hv := congrArg Fin.val hfin; dsimp at hv
      have hi := i.2; have hj := j.2
      exact Fin.ext (by split_ifs at hv <;> omega)
  · intro _
    simp only [canonPathList, List.getElem_ofFn, eval_adjAtom_cfGraphConfig,
      cfVertexEquiv_symm_mul3, Equiv.symm_apply_apply, cfVertexAdj_dom_pairGad,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : u < v
    · left; exact ⟨by rw [pairU_pairIdx huv, min_eq_left hlt.le], by simp [hlt]⟩
    · right; have hgt : v < u := by omega
      exact ⟨by rw [pairV_pairIdx huv, max_eq_left hgt.le], by simp [hlt]⟩
  · intro i hi _ _
    simp only [canonPathList, List.getElem_ofFn, eval_adjAtom_cfGraphConfig,
      Equiv.symm_apply_apply, cfVertexAdj_pairGad_pairGad, decide_true, Bool.true_and,
      pairLocalAdj_eq, Bool.or_eq_true]
    by_cases hlt : u < v
    · left; simp only [hlt, ↓reduceIte, pairLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      left; left; left; left; left; left; left; left; exact ⟨by omega, trivial⟩
    · right; simp only [hlt, ↓reduceIte, pairLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      left; left; left; left; left; left; left; left; exact ⟨by omega, by omega⟩
  · intro _
    simp only [canonPathList, List.getElem_ofFn, eval_adjAtom_cfGraphConfig,
      cfVertexEquiv_symm_mul3, Equiv.symm_apply_apply, cfVertexAdj_pairGad_dom,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : u < v
    · right; exact ⟨by rw [pairV_pairIdx huv, max_eq_right hlt.le], by simp [hlt]⟩
    · left; have hgt : v < u := by omega
      exact ⟨by rw [pairU_pairIdx huv, min_eq_right hgt.le], by simp [hlt]⟩

theorem isPathWitness_dom_unique (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) {u v : ℕ} (huv : u ≠ v) (ps : List ℕ)
    (hp : IsPathWitness (cfGraphConfig n hn c) n (3 * u) (3 * v) ps) :
    ps = canonPathList n hn u v := by
  obtain ⟨hlen, hnd, h0, hstep, hlast⟩ := hp
  let e := cfVertexEquiv n hn
  let q : Fin n → CFVertex n := fun i => e.symm (ps[i.1]'(by rw [hlen]; exact i.2))
  have hnd_a : ∀ i : Fin n, q i ≠ .dom u := by
    intro i hi
    have : 3 * u = ps[i.1]'(by omega) := by
      have := (congrArg e hi).symm; rwa [e.apply_symm_apply] at this
    exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ (this ▸ List.getElem_mem _))
  have hnd_b : ∀ i : Fin n, q i ≠ .dom v := by
    intro i hi
    have : 3 * v = ps[i.1]'(by omega) := by
      have := (congrArg e hi).symm; rwa [e.apply_symm_apply] at this
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (this ▸ List.getElem_mem _)
  have hq_inj : Function.Injective q := by
    intro i j hij
    have hnd_ps := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have h1 := (List.nodup_iff_injective_getElem.mp hnd_ps)
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) (e.symm.injective hij)
    exact Fin.ext (by have hv := congrArg Fin.val h1; exact hv)
  have hq0_adj : cfVertexAdj n c (.dom u) (q ⟨0, by omega⟩) = true := by
    simpa [q, eval_adjAtom_cfGraphConfig, cfVertexEquiv_symm_mul3] using h0 (by omega)
  have hq_step : ∀ i (hi : i + 1 < n),
      cfVertexAdj n c (q ⟨i, by omega⟩) (q ⟨i + 1, hi⟩) = true := fun i hi => by
    simpa [q, eval_adjAtom_cfGraphConfig] using hstep i hi (by omega) (by omega)
  have hq_last : cfVertexAdj n c (q ⟨n - 1, by omega⟩) (.dom v) = true := by
    simpa [q, eval_adjAtom_cfGraphConfig, cfVertexEquiv_symm_mul3] using hlast (by omega)
  have htrap : ∀ (M : Set (CFVertex n)) (att : CFVertex n),
      (∀ x ∈ M, ∀ y ∉ M, cfVertexAdj n c x y = true → y = att) →
      .dom v ∉ M → .dom v ≠ att →
      ∀ r (hr : r < n), q ⟨r, hr⟩ ∈ M →
      (∀ t (ht : t < n), r < t → q ⟨t, ht⟩ ≠ att) → False := by
    intro M att hcut hv_nM hv_att r hr hrM hno_att
    have hall : ∀ d (hd : r + d < n), q ⟨r + d, hd⟩ ∈ M := by
      intro d; induction d with
      | zero => intro _; exact hrM
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hst := hq_step (r + d) hd
        by_contra hnM
        exact hno_att (r + d + 1) hd (by omega) (hcut _ hprev _ hnM hst)
    have hlastM : q ⟨n - 1, by omega⟩ ∈ M := by
      convert hall (n - 1 - r) (by omega) using 2; exact Fin.ext (by dsimp; omega)
    exact hv_att (hcut _ hlastM _ hv_nM hq_last)
  have hstart : ∃ (p₀ : ℕ) (fwd : Bool),
      u = (if fwd then pairU p₀ else pairV p₀) ∧
      q ⟨0, by omega⟩ = .pairGad p₀ ⟨if fwd then 0 else n - 1,
        by rw [cfPairSize_eq]; cases fwd <;> simp; omega⟩ := by
    cases hq0 : q ⟨0, by omega⟩ with
    | dom w => rw [hq0] at hq0_adj; simp [cfVertexAdj_dom_dom] at hq0_adj
    | domMark w i =>
      rw [hq0] at hq0_adj
      simp only [cfVertexAdj_dom_domMark, Bool.and_eq_true, decide_eq_true_eq] at hq0_adj
      obtain ⟨rfl, _⟩ := hq0_adj
      exfalso
      refine htrap (Set.range (CFVertex.domMark u)) (.dom u) ?_ (by rintro ⟨_, h⟩; cases h)
        (by intro h; injection h; omega) 0 (by omega) ⟨i, hq0.symm⟩ (fun t ht _ => hnd_a ⟨t, ht⟩)
      rintro _ ⟨s, rfl⟩ y hy hadj
      cases y with
      | dom w =>
        simp only [cfVertexAdj_domMark_dom, Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact congrArg CFVertex.dom hadj.1
      | domMark w t =>
        simp only [cfVertexAdj_domMark_domMark, Bool.and_eq_true, decide_eq_true_eq] at hadj
        exact absurd ⟨t, by rw [hadj.1]⟩ hy
      | pairGad _ _ => simp [cfVertexAdj_domMark_pairGad] at hadj
    | pairGad p₀ j =>
      rw [hq0] at hq0_adj
      simp only [cfVertexAdj_dom_pairGad, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hq0_adj
      rcases hq0_adj with ⟨hu, hj0⟩ | ⟨hu, hjn1⟩
      · exact ⟨p₀, true, hu, by congr 1; exact Fin.ext hj0⟩
      · exact ⟨p₀, false, hu, by congr 1; exact Fin.ext hjn1⟩
  obtain ⟨p₀, fwd, hu_eq, hq0⟩ := hstart
  have hno_pairM : ∀ (r : ℕ) (hr : r < n) (j : Fin (cfPairSize n)),
      q ⟨r, hr⟩ = .pairGad p₀ j → j.1 < n := by
    intro r hr j hqr
    by_contra hge
    have htrap_mark : ∀ (off m att : ℕ) (hatt : att < cfPairSize n) (hoff : off + m ≤ cfPairSize n)
        (hlo : off ≤ j.1) (hhi : j.1 < off + m)
        (hspec :
          (off = n ∧ m = n + 1 ∧ att = if symEdge c (pairU p₀) (pairV p₀) then 0 else 1) ∨
          (off = 2 * n + 1 ∧ m = n + 1 ∧
            att = if symEdge c (pairU p₀) (pairV p₀) then n - 1 else n - 2) ∨
          (off = 3 * n + 2 ∧ m = n + 2 ∧ att = if symEdge c (pairU p₀) (pairV p₀) then 1 else 0) ∨
          (off = 4 * n + 4 ∧ m = n + 2 ∧
            att = if symEdge c (pairU p₀) (pairV p₀) then n - 2 else n - 1)), False := by
      intro off m att hatt hoff hlo hhi hspec
      let M : Set (CFVertex n) := Set.range fun s : Fin m => .pairGad p₀ ⟨off + s.1, by omega⟩
      have hcut : ∀ x ∈ M, ∀ y ∉ M, cfVertexAdj n c x y = true → y = .pairGad p₀ ⟨att, hatt⟩ := by
        obtain ⟨hcut_loc, _, _⟩ :=
          pairLocalAdj_marker_helper n hn (symEdge c (pairU p₀) (pairV p₀)) hspec
        rintro _ ⟨s, rfl⟩ y hy hadj
        cases y with
        | dom _ =>
          simp only [cfVertexAdj_pairGad_dom, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hadj
          rcases hspec with
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
        | domMark _ _ => simp [cfVertexAdj_pairGad_domMark] at hadj
        | pairGad q' k =>
          simp only [cfVertexAdj_pairGad_pairGad, Bool.and_eq_true, decide_eq_true_eq] at hadj
          obtain ⟨rfl, hloc⟩ := hadj
          have hk_out : ¬ (off ≤ k.1 ∧ k.1 < off + m) := by
            rintro ⟨h1, h2⟩
            exact hy ⟨⟨k.1 - off, by omega⟩, by dsimp only; congr 1; apply Fin.ext; dsimp; omega⟩
          congr 1; exact Fin.ext (hcut_loc s.1 s.2 k.1 (by omega) hloc)
      have hqrM : q ⟨r, hr⟩ ∈ M :=
        ⟨⟨j.1 - off, by omega⟩, by dsimp only; rw [hqr]; congr 1; apply Fin.ext; dsimp; omega⟩
      have hex : ∃ (s : ℕ) (_ : s < r), q ⟨s + 1, by omega⟩ ∈ M ∧ q ⟨s, by omega⟩ ∉ M := by
        have hexM : ∃ (k : ℕ), k ≤ r ∧ ∃ hk : k < n, q ⟨k, hk⟩ ∈ M := ⟨r, le_rfl, hr, hqrM⟩
        let k := Nat.find hexM
        have hk := Nat.find_spec hexM
        have hk_pos : 0 < k := by
          by_contra hk0; have hk0' : k = 0 := by omega
          rcases hk.2.2 with ⟨s, hs⟩
          have hs0 : CFVertex.pairGad p₀ ⟨off + s.1, by omega⟩ = q ⟨0, by omega⟩ := by
            convert hs using 2; exact Fin.ext hk0'.symm
          rw [hq0] at hs0; injection hs0 with _ hfin
          have hv := congrArg Fin.val hfin; dsimp at hv
          rcases hspec with
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            (cases fwd <;> simp at hv <;> omega)
        have hprev_nM : q ⟨k - 1, by omega⟩ ∉ M := fun hm =>
          Nat.find_min hexM (show k - 1 < k by omega) ⟨by omega, by omega, hm⟩
        refine ⟨k - 1, by omega, ?_, hprev_nM⟩
        convert hk.2.2 using 2; exact Fin.ext (by dsimp; omega)
      obtain ⟨s, hs_lt, hs1M, hs_nM⟩ := hex
      have hqs_att : q ⟨s, by omega⟩ = .pairGad p₀ ⟨att, hatt⟩ := by
        have hst := hq_step s (by omega)
        rw [cfVertexAdj_symm] at hst
        exact hcut _ hs1M _ hs_nM hst
      refine htrap M (.pairGad p₀ ⟨att, hatt⟩) hcut (by rintro ⟨_, h⟩; cases h)
        (by intro h; cases h) (s + 1) (by omega) hs1M (fun t ht hgt hatt_t => ?_)
      have hfin := hq_inj (hatt_t.trans hqs_att.symm)
      have hv := congrArg Fin.val hfin; dsimp at hv; omega
    have hj_lt : j.1 < 5 * n + 6 := by have := j.2; have := cfPairSize_eq n; omega
    by_cases h1 : j.1 < 2 * n + 1
    · exact htrap_mark n (n + 1) _ (by rw [cfPairSize_eq]; split_ifs <;> omega)
        (by rw [cfPairSize_eq]; omega) (by omega) (by omega) (.inl ⟨rfl, rfl, rfl⟩)
    · by_cases h2 : j.1 < 3 * n + 2
      · exact htrap_mark (2 * n + 1) (n + 1) _ (by rw [cfPairSize_eq]; split_ifs <;> omega)
          (by rw [cfPairSize_eq]; omega) (by omega) (by omega) (.inr (.inl ⟨rfl, rfl, rfl⟩))
      · by_cases h3 : j.1 < 4 * n + 4
        · exact htrap_mark (3 * n + 2) (n + 2) _ (by rw [cfPairSize_eq]; split_ifs <;> omega)
            (by rw [cfPairSize_eq]; omega) (by omega) (by omega)
            (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
        · exact htrap_mark (4 * n + 4) (n + 2) _ (by rw [cfPairSize_eq]; split_ifs <;> omega)
            (by rw [cfPairSize_eq]; omega) (by omega) (by omega)
            (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
  let pos (r : ℕ) : ℕ := if fwd then r else n - 1 - r
  have hpos_lt : ∀ r < n, pos r < cfPairSize n := fun r hr => by
    dsimp only [pos]; rw [cfPairSize_eq]; cases fwd <;> simp <;> omega
  have hwalk : ∀ r (hr : r < n), q ⟨r, hr⟩ = .pairGad p₀ ⟨pos r, hpos_lt r hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      cases r with
      | zero => convert hq0 using 2
      | succ r =>
        have hpr := ih r (by omega) (by omega)
        have hst := hq_step r hr
        rw [hpr] at hst
        cases hqr : q ⟨r + 1, hr⟩ with
        | dom w =>
          rw [hqr] at hst
          simp only [cfVertexAdj_pairGad_dom, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hst
          rcases hst with ⟨rfl, h0⟩ | ⟨rfl, hn1⟩
          · have hr0 : r = 0 ∧ fwd = true := by
              dsimp only [pos] at h0
              cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true] at h0
              · omega
              · exact ⟨by omega, rfl⟩
            have : q ⟨r + 1, hr⟩ = .dom u := by rw [hqr, hu_eq, hr0.2]; rfl
            exact absurd this (hnd_a ⟨r + 1, hr⟩)
          · have hr0 : r = 0 ∧ fwd = false := by
              dsimp only [pos] at hn1
              cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true] at hn1
              · exact ⟨by omega, rfl⟩
              · omega
            have : q ⟨r + 1, hr⟩ = .dom u := by rw [hqr, hu_eq, hr0.2]; rfl
            exact absurd this (hnd_a ⟨r + 1, hr⟩)
        | domMark _ _ => rw [hqr] at hst; simp [cfVertexAdj_pairGad_domMark] at hst
        | pairGad p₁ j =>
          rw [hqr] at hst
          simp only [cfVertexAdj_pairGad_pairGad, Bool.and_eq_true, decide_eq_true_eq] at hst
          obtain ⟨rfl, hloc⟩ := hst
          have hj_lt : j.1 < n := hno_pairM (r + 1) hr j hqr
          have hpos_r_lt : pos r < n := by dsimp only [pos]; cases fwd <;> simp <;> omega
          have hstep_j : j.1 = pos r + 1 ∨ pos r = j.1 + 1 := by
            cases symEdge c (pairU p₀) (pairV p₀) <;>
            simp only [pairLocalAdj_eq, pairLocalAdjDir_eq, rmAttach_eq, rmLocalAdjDir_eq,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hloc <;> omega
          congr 1; apply Fin.ext; dsimp only
          by_cases hr0 : r = 0
          · subst hr0; dsimp only [pos] at hstep_j ⊢; cases fwd <;> simp at hstep_j ⊢ <;> omega
          · have hprev := ih (r - 1) (by omega) (by omega)
            have hne_prev : j.1 ≠ pos (r - 1) := by
              intro heq
              have hq_eq : q ⟨r + 1, hr⟩ = q ⟨r - 1, by omega⟩ := by
                rw [hqr, hprev]; congr 1; exact Fin.ext heq
              have hv := congrArg Fin.val (hq_inj hq_eq); dsimp at hv; omega
            dsimp only [pos] at hstep_j hne_prev ⊢
            cases fwd <;> simp at hstep_j hne_prev ⊢ <;> omega
  have hlast_q := hwalk (n - 1) (by omega)
  rw [hlast_q] at hq_last
  simp only [cfVertexAdj_pairGad_dom, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hq_last
  have hv_eq : v = if fwd then pairV p₀ else pairU p₀ := by
    dsimp only [pos] at hq_last
    cases fwd <;> simp at hq_last ⊢ <;> omega
  have hp0_eq : p₀ = pairIdx u v := by
    have hlt := pairU_lt_pairV p₀
    cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true] at hu_eq hv_eq
    · rw [hu_eq, hv_eq, pairIdx_comm, pairIdx_pairU_pairV]
    · rw [hu_eq, hv_eq, pairIdx_pairU_pairV]
  have hfwd_eq : fwd = decide (u < v) := by
    have hlt := pairU_lt_pairV p₀
    cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true] at hu_eq hv_eq
    · symm; simp [hu_eq, hv_eq, show ¬ pairV p₀ < pairU p₀ by omega]
    · symm; simp [hu_eq, hv_eq, hlt]
  apply List.ext_getElem (by simp [hlen, canonPathList])
  intro i hi _
  simp only [canonPathList, List.getElem_ofFn]
  have hwi := hwalk i (by omega)
  dsimp only [q, pos] at hwi
  rw [← e.apply_symm_apply (ps[i]'hi), hwi]
  congr 1; rw [hp0_eq]; congr 1; apply Fin.ext; dsimp only
  rw [hfwd_eq]; by_cases hlt : u < v <;> simp [hlt]

/-! ### 2. Edge-reading equivalences and non-designated predicate `isNonDesig` -/

theorem symEdge_true_iff_exists_marker_n1 (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) {u v : ℕ} (huv : u ≠ v) :
    symEdge c u v = true ↔
      ∃ ws, IsMarkerWitness (cfGraphConfig n hn c) (n + 1)
        ((canonPathList n hn u v)[0]'(by simp [canonPathList]; omega)) ws := by
  let p := pairIdx u v
  have hsym_p : symEdge c (pairU p) (pairV p) = symEdge c u v := by
    dsimp only [p]; rw [pairU_pairIdx huv, pairV_pairIdx huv]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, symEdge_comm]
  constructor
  · intro hedge
    by_cases hlt : u < v
    · refine ⟨canonPairMark1List n hn p, ?_⟩
      have h1 := isMarkerWitness_canonPairMark1 n hn c p
      convert h1 using 2
      simp only [canonPathList, List.getElem_ofFn, pairMark1Att_eq, hlt, hsym_p, hedge, ↓reduceIte]
      rfl
    · refine ⟨canonPairMark2List n hn p, ?_⟩
      have h2 := isMarkerWitness_canonPairMark2 n hn c p
      convert h2 using 2
      simp only [canonPathList, List.getElem_ofFn, pairMark2Att_eq, hlt, hsym_p, hedge, ↓reduceIte]
      rfl
  · rintro ⟨ws, hw⟩
    rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) hw with
      ⟨h, _⟩ | ⟨_, q, ⟨ha, _⟩ | ⟨ha, _⟩⟩ | ⟨h, _⟩
    · omega
    · simp only [canonPathList, List.getElem_ofFn] at ha
      have hinj := (cfVertexEquiv n hn).injective ha
      rw [pairMark1Att_eq] at hinj
      injection hinj with hpq hfin; subst hpq
      have hv := congrArg Fin.val hfin; dsimp at hv
      rw [← hsym_p]
      cases h : symEdge c (pairU p) (pairV p)
      · dsimp only [p] at h; by_cases hlt : u < v <;> simp [hlt, h] at hv; omega
      · rfl
    · simp only [canonPathList, List.getElem_ofFn] at ha
      have hinj := (cfVertexEquiv n hn).injective ha
      rw [pairMark2Att_eq] at hinj
      injection hinj with hpq hfin; subst hpq
      have hv := congrArg Fin.val hfin; dsimp at hv
      rw [← hsym_p]
      cases h : symEdge c (pairU p) (pairV p)
      · dsimp only [p] at h; by_cases hlt : u < v <;> simp [hlt, h] at hv <;> omega
      · rfl
    · omega

theorem symEdge_false_iff_exists_marker_n2 (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) {u v : ℕ} (huv : u ≠ v) :
    symEdge c u v = false ↔
      ∃ ws, IsMarkerWitness (cfGraphConfig n hn c) (n + 2)
        ((canonPathList n hn u v)[0]'(by simp [canonPathList]; omega)) ws := by
  let p := pairIdx u v
  have hsym_p : symEdge c (pairU p) (pairV p) = symEdge c u v := by
    dsimp only [p]; rw [pairU_pairIdx huv, pairV_pairIdx huv]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, symEdge_comm]
  constructor
  · intro hedge
    by_cases hlt : u < v
    · refine ⟨canonPairMark3List n hn p, ?_⟩
      have h3 := isMarkerWitness_canonPairMark3 n hn c p
      convert h3 using 2
      simp only [canonPathList, List.getElem_ofFn, pairMark3Att_eq, hlt, hsym_p, hedge,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    · refine ⟨canonPairMark4List n hn p, ?_⟩
      have h4 := isMarkerWitness_canonPairMark4 n hn c p
      convert h4 using 2
      simp only [canonPathList, List.getElem_ofFn, pairMark4Att_eq, hlt, hsym_p, hedge,
        Bool.false_eq_true, ↓reduceIte]
      rfl
  · rintro ⟨ws, hw⟩
    rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) hw with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, q, ⟨ha, _⟩ | ⟨ha, _⟩⟩
    · omega
    · omega
    · simp only [canonPathList, List.getElem_ofFn] at ha
      have hinj := (cfVertexEquiv n hn).injective ha
      rw [pairMark3Att_eq] at hinj
      injection hinj with hpq hfin; subst hpq
      have hv := congrArg Fin.val hfin; dsimp at hv
      rw [← hsym_p]
      cases h : symEdge c (pairU p) (pairV p)
      · rfl
      · dsimp only [p] at h; by_cases hlt : u < v <;> simp [hlt, h] at hv; omega
    · simp only [canonPathList, List.getElem_ofFn] at ha
      have hinj := (cfVertexEquiv n hn).injective ha
      rw [pairMark4Att_eq] at hinj
      injection hinj with hpq hfin; subst hpq
      have hv := congrArg Fin.val hfin; dsimp at hv
      rw [← hsym_p]
      cases h : symEdge c (pairU p) (pairV p)
      · rfl
      · dsimp only [p] at h; by_cases hlt : u < v <;> simp [hlt, h] at hv <;> omega

/-- Purely existential characterization of non-designated vertices in `cfGraphConfig n hn c`:
either a path vertex between two designated vertices, a domain-marker `R_n` vertex, or a
pair-gadget `R_{n+1}` / `R_{n+2}` marker vertex. -/
@[expose] def isNonDesig (d : RelationalConfiguration Language.graph ℕ) (n x : ℕ) : Prop :=
  (∃ a b ps, a ≠ b ∧ isDesig d a ∧ isDesig d b ∧ IsPathWitness d n a b ps ∧ x ∈ ps) ∨
  (∃ a ws, isDesig d a ∧ IsMarkerWitness d n a ws ∧ x ∈ ws) ∨
  (∃ a b ps y ws, a ≠ b ∧ isDesig d a ∧ isDesig d b ∧ IsPathWitness d n a b ps ∧
    y ∈ ps ∧ (IsMarkerWitness d (n + 1) y ws ∨ IsMarkerWitness d (n + 2) y ws) ∧ x ∈ ws)

theorem isNonDesig_of_perm_smul {c d : RelationalConfiguration Language.graph ℕ}
    {f : Equiv.Perm ℕ} (hf : f • c = d) (n x : ℕ) :
    isNonDesig c n x ↔ isNonDesig d n (f x) := by
  have hfwd : ∀ {c₁ c₂ : RelationalConfiguration Language.graph ℕ} {g : Equiv.Perm ℕ},
      g • c₁ = c₂ → ∀ u, isNonDesig c₁ n u → isNonDesig c₂ n (g u) := by
    intro c₁ c₂ g hg u hu
    rcases hu with ⟨a, b, ps, hne, ha, hb, hp, hu⟩ | ⟨a, ws, ha, hw, hu⟩ |
      ⟨a, b, ps, y, ws, hne, ha, hb, hp, hy, hw, hu⟩
    · exact .inl ⟨g a, g b, ps.map g, g.injective.ne hne,
        (isDesig_of_perm_smul hg a).mp ha, (isDesig_of_perm_smul hg b).mp hb,
        (isPathWitness_of_perm_smul hg n a b ps).mp hp, List.mem_map_of_mem hu⟩
    · exact .inr (.inl ⟨g a, ws.map g, (isDesig_of_perm_smul hg a).mp ha,
        (isMarkerWitness_of_perm_smul hg n a ws).mp hw, List.mem_map_of_mem hu⟩)
    · refine .inr (.inr ⟨g a, g b, ps.map g, g y, ws.map g, g.injective.ne hne,
        (isDesig_of_perm_smul hg a).mp ha, (isDesig_of_perm_smul hg b).mp hb,
        (isPathWitness_of_perm_smul hg n a b ps).mp hp, List.mem_map_of_mem hy, ?_,
        List.mem_map_of_mem hu⟩)
      rcases hw with h1 | h2
      · exact .inl ((isMarkerWitness_of_perm_smul hg (n + 1) y ws).mp h1)
      · exact .inr ((isMarkerWitness_of_perm_smul hg (n + 2) y ws).mp h2)
  exact ⟨hfwd hf x, fun h => by
    have := hfwd (inv_smul_eq_iff.mpr hf.symm) (f x) h
    simpa using this⟩

theorem isNonDesig_cfGraphConfig_iff (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (x : ℕ) :
    isNonDesig (cfGraphConfig n hn c) n x ↔ ¬ isDesig (cfGraphConfig n hn c) x := by
  rw [isDesig_cfGraphConfig_iff n hn c x]
  constructor
  · rintro (⟨a, b, ps, hne, ha, hb, hp, hx⟩ | ⟨a, ws, ha, hw, hx⟩ |
      ⟨a, b, ps, y, ws, hne, ha, hb, hp, hy, hw, hx⟩)
    · rw [isDesig_cfGraphConfig_iff] at ha hb
      have hu : a = 3 * (a / 3) := by omega
      have hv : b = 3 * (b / 3) := by omega
      rw [hu, hv] at hp
      have hps := isPathWitness_dom_unique n hn c (by omega) ps hp
      rw [hps] at hx
      simp only [canonPathList, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx; rw [cfVertexEquiv_pairGad]; omega
    · rw [isDesig_cfGraphConfig_iff] at ha
      have hu : a = 3 * (a / 3) := by omega
      rw [hu] at hw
      have hws := isMarkerWitness_dom_unique n hn c (a / 3) ws hw
      rw [hws] at hx
      simp only [canonDomMarkList_eq, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx; rw [cfVertexEquiv_domMark]; omega
    · rcases hw with h1 | h2
      · rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) h1 with
          ⟨h, _⟩ | ⟨_, p, ⟨_, hws⟩ | ⟨_, hws⟩⟩ | ⟨h, _⟩
        · omega
        · rw [hws] at hx; simp only [canonPairMark1List_eq, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx; rw [pairMark1Emb_eq, cfVertexEquiv_pairGad]; omega
        · rw [hws] at hx; simp only [canonPairMark2List_eq, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx; rw [pairMark2Emb_eq, cfVertexEquiv_pairGad]; omega
        · omega
      · rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) h2 with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, p, ⟨_, hws⟩ | ⟨_, hws⟩⟩
        · omega
        · omega
        · rw [hws] at hx; simp only [canonPairMark3List_eq, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx; rw [pairMark3Emb_eq, cfVertexEquiv_pairGad]; omega
        · rw [hws] at hx; simp only [canonPairMark4List_eq, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx; rw [pairMark4Emb_eq, cfVertexEquiv_pairGad]; omega
  · intro hmod
    have heq : cfVertexEquiv n hn ((cfVertexEquiv n hn).symm x) = x :=
      (cfVertexEquiv n hn).apply_symm_apply x
    cases hx : (cfVertexEquiv n hn).symm x with
    | dom v =>
      have : x = 3 * v := by rw [← heq, hx]; rfl
      omega
    | domMark v i =>
      right; left
      refine ⟨3 * v, canonDomMarkList n hn v, isDesig_cfGraphConfig_dom n hn c v,
        isMarkerWitness_canonDomMark n hn c v, ?_⟩
      rw [← heq, hx]; simp only [canonDomMarkList_eq, List.mem_ofFn]
      exact ⟨i, rfl⟩
    | pairGad p j =>
      let u := pairU p; let v := pairV p
      have hlt : u < v := pairU_lt_pairV p
      have huv : u ≠ v := Nat.ne_of_lt hlt
      have hp_idx : pairIdx u v = p := pairIdx_pairU_pairV p
      have hpath := isPathWitness_canonPath n hn c huv
      have hmem_path : ∀ r (hr : r < n),
          cfVertexEquiv n hn (.pairGad p ⟨r, by rw [cfPairSize_eq]; omega⟩) ∈
            canonPathList n hn u v := by
        intro r hr
        simp only [canonPathList, List.mem_ofFn]
        refine ⟨⟨r, hr⟩, ?_⟩
        simp only [hlt, ↓reduceIte, hp_idx]
      by_cases hj_n : j.1 < n
      · left
        refine ⟨3 * u, 3 * v, canonPathList n hn u v, by omega,
          isDesig_cfGraphConfig_dom n hn c u, isDesig_cfGraphConfig_dom n hn c v, hpath, ?_⟩
        rw [← heq, hx]; exact hmem_path j.1 hj_n
      · right; right
        have hj_lt : j.1 < 5 * n + 6 := by have := j.2; have := cfPairSize_eq n; omega
        by_cases h1 : j.1 < 2 * n + 1
        · refine ⟨3 * u, 3 * v, canonPathList n hn u v,
            cfVertexEquiv n hn (pairMark1Att n hn c p), canonPairMark1List n hn p,
            by omega, isDesig_cfGraphConfig_dom n hn c u, isDesig_cfGraphConfig_dom n hn c v,
            hpath, ?_, .inl (isMarkerWitness_canonPairMark1 n hn c p), ?_⟩
          · rw [pairMark1Att_eq]
            exact hmem_path _ (by split_ifs <;> omega)
          · rw [← heq, hx]; simp only [canonPairMark1List_eq, List.mem_ofFn]
            exact ⟨⟨j.1 - n, by omega⟩,
              by rw [pairMark1Emb_eq]; congr 2; apply Fin.ext; dsimp; omega⟩
        · by_cases h2 : j.1 < 3 * n + 2
          · refine ⟨3 * u, 3 * v, canonPathList n hn u v,
              cfVertexEquiv n hn (pairMark2Att n hn c p), canonPairMark2List n hn p,
              by omega, isDesig_cfGraphConfig_dom n hn c u, isDesig_cfGraphConfig_dom n hn c v,
              hpath, ?_, .inl (isMarkerWitness_canonPairMark2 n hn c p), ?_⟩
            · rw [pairMark2Att_eq]
              exact hmem_path _ (by split_ifs <;> omega)
            · rw [← heq, hx]; simp only [canonPairMark2List_eq, List.mem_ofFn]
              exact ⟨⟨j.1 - (2 * n + 1), by omega⟩,
                by rw [pairMark2Emb_eq]; congr 2; apply Fin.ext; dsimp; omega⟩
          · by_cases h3 : j.1 < 4 * n + 4
            · refine ⟨3 * u, 3 * v, canonPathList n hn u v,
                cfVertexEquiv n hn (pairMark3Att n hn c p), canonPairMark3List n hn p,
                by omega, isDesig_cfGraphConfig_dom n hn c u, isDesig_cfGraphConfig_dom n hn c v,
                hpath, ?_, .inr (isMarkerWitness_canonPairMark3 n hn c p), ?_⟩
              · rw [pairMark3Att_eq]
                exact hmem_path _ (by split_ifs <;> omega)
              · rw [← heq, hx]; simp only [canonPairMark3List_eq, List.mem_ofFn]
                exact ⟨⟨j.1 - (3 * n + 2), by omega⟩,
                  by rw [pairMark3Emb_eq]; congr 2; apply Fin.ext; dsimp; omega⟩
            · refine ⟨3 * u, 3 * v, canonPathList n hn u v,
                cfVertexEquiv n hn (pairMark4Att n hn c p), canonPairMark4List n hn p,
                by omega, isDesig_cfGraphConfig_dom n hn c u, isDesig_cfGraphConfig_dom n hn c v,
                hpath, ?_, .inr (isMarkerWitness_canonPairMark4 n hn c p), ?_⟩
              · rw [pairMark4Att_eq]
                exact hmem_path _ (by split_ifs <;> omega)
              · rw [← heq, hx]; simp only [canonPairMark4List_eq, List.mem_ofFn]
                exact ⟨⟨j.1 - (4 * n + 4), by omega⟩,
                  by rw [pairMark4Emb_eq]; congr 2; apply Fin.ext; dsimp; omega⟩

end CycleFreePaths

end Papers.arxiv_2512_09832
