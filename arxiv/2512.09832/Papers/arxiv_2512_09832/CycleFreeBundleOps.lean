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

public import Papers.arxiv_2512_09832.CycleFreeOps

/-!
# Cycle-Free Coding: Unique Domain-Marker & Pair-Bundle Turing Operators

This module builds on `CycleFreeOps` to construct the Turing operators extracting unique domain
markers (`uniqueDomMark`) and simultaneous pair-gadget bundles (`uniquePairBundle`) on
`cfIsoDiagSet n hn`.
-/

public section

open FirstOrder FirstOrder.Language SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

section CycleFreeBundleOps

/-! ### 4. Unique domain-marker and pair-bundle Turing operators -/

/-- Unique domain marker `R_n` list for the `v`-th designated vertex of `d`. -/
noncomputable def uniqueDomMark (n : ℕ) (d : RelationalConfiguration Language.graph ℕ) (v : ℕ) :
    List ℕ :=
  let _ := Classical.dec
  if h : ∃ ws, IsMarkerWitness d n (Nat.nth (isDesig d) v) ws then Classical.choose h else []

theorem uniqueDomMark_eq_of_unique {n : ℕ} {d : RelationalConfiguration Language.graph ℕ} {v : ℕ}
    {ws : List ℕ} (hws : IsMarkerWitness d n (Nat.nth (isDesig d) v) ws)
    (huniq : ∀ ws', IsMarkerWitness d n (Nat.nth (isDesig d) v) ws' → ws' = ws) :
    uniqueDomMark n d v = ws := by
  have hex : ∃ ws', IsMarkerWitness d n (Nat.nth (isDesig d) v) ws' := ⟨ws, hws⟩
  dsimp only [uniqueDomMark]
  rw [dite_eq_left hex]
  exact huniq _ (Classical.choose_spec hex)

/-- Simultaneous pair-gadget bundle: `(adjBit, ps ++ m1 ++ m2 ++ m3 ++ m4)` for pair `p` on
`(domNth d (pairU p), domNth d (pairV p))`. -/
@[expose] def IsPairBundle (n : ℕ) (d : RelationalConfiguration Language.graph ℕ)
    (a b : ℕ) (adj : Bool) (ps m1 m2 m3 m4 : List ℕ) : Prop :=
  IsPathWitness d n a b ps ∧
  IsMarkerWitness d (n + 1) (if adj then ps.getD 0 0 else ps.getD 1 0) m1 ∧
  IsMarkerWitness d (n + 1) (if adj then ps.getD (n - 1) 0 else ps.getD (n - 2) 0) m2 ∧
  IsMarkerWitness d (n + 2) (if adj then ps.getD 1 0 else ps.getD 0 0) m3 ∧
  IsMarkerWitness d (n + 2) (if adj then ps.getD (n - 2) 0 else ps.getD (n - 1) 0) m4

theorem isPairBundle_of_perm_smul {n : ℕ} (hn : 4 ≤ n)
    {c d : RelationalConfiguration Language.graph ℕ} {f : Equiv.Perm ℕ} (hf : f • c = d)
    (a b : ℕ) (adj : Bool) (ps m1 m2 m3 m4 : List ℕ) :
    IsPairBundle n c a b adj ps m1 m2 m3 m4 ↔
      IsPairBundle n d (f a) (f b) adj (ps.map f) (m1.map f) (m2.map f) (m3.map f) (m4.map f) := by
  have hget : ∀ (l : List ℕ) (i : ℕ), i < l.length → (l.map f).getD i 0 = f (l.getD i 0) :=
    fun l i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  constructor
  · rintro ⟨hp, hm1, hm2, hm3, hm4⟩
    have hlen := hp.1
    have hp' := (isPathWitness_of_perm_smul hf n a b ps).mp hp
    refine ⟨hp', ?_, ?_, ?_, ?_⟩
    · have h1 := (isMarkerWitness_of_perm_smul hf (n + 1) _ m1).mp hm1
      cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;>
        rwa [hget ps _ (by omega)]
    · have h2 := (isMarkerWitness_of_perm_smul hf (n + 1) _ m2).mp hm2
      cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at h2 ⊢ <;>
        rwa [hget ps _ (by omega)]
    · have h3 := (isMarkerWitness_of_perm_smul hf (n + 2) _ m3).mp hm3
      cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at h3 ⊢ <;>
        rwa [hget ps _ (by omega)]
    · have h4 := (isMarkerWitness_of_perm_smul hf (n + 2) _ m4).mp hm4
      cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at h4 ⊢ <;>
        rwa [hget ps _ (by omega)]
  · rintro ⟨hp, hm1, hm2, hm3, hm4⟩
    have hp' := (isPathWitness_of_perm_smul hf n a b ps).mpr hp
    have hlen := hp'.1
    refine ⟨hp', ?_, ?_, ?_, ?_⟩
    · cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at hm1 ⊢ <;>
        (rw [hget ps _ (by omega)] at hm1
         exact (isMarkerWitness_of_perm_smul hf (n + 1) _ m1).mpr hm1)
    · cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at hm2 ⊢ <;>
        (rw [hget ps _ (by omega)] at hm2
         exact (isMarkerWitness_of_perm_smul hf (n + 1) _ m2).mpr hm2)
    · cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at hm3 ⊢ <;>
        (rw [hget ps _ (by omega)] at hm3
         exact (isMarkerWitness_of_perm_smul hf (n + 2) _ m3).mpr hm3)
    · cases adj <;> simp only [↓reduceIte, Bool.false_eq_true] at hm4 ⊢ <;>
        (rw [hget ps _ (by omega)] at hm4
         exact (isMarkerWitness_of_perm_smul hf (n + 2) _ m4).mpr hm4)

/-- Canonical `(5n+6)`-vertex pair gadget list oriented from `u` to `v` (`u ≠ v`). -/
@[expose] def canonPairBundleList (n : ℕ) (hn : 4 ≤ n) (u v : ℕ) : List ℕ :=
  let p := pairIdx u v
  if u < v then
    canonPathList n hn u v ++ canonPairMark1List n hn p ++ canonPairMark2List n hn p ++
      canonPairMark3List n hn p ++ canonPairMark4List n hn p
  else
    canonPathList n hn u v ++ canonPairMark2List n hn p ++ canonPairMark1List n hn p ++
      canonPairMark4List n hn p ++ canonPairMark3List n hn p

theorem canonPairBundleList_eq (n : ℕ) (hn : 4 ≤ n) (u v : ℕ) :
    canonPairBundleList n hn u v =
      if u < v then
        canonPathList n hn u v ++ canonPairMark1List n hn (pairIdx u v) ++
          canonPairMark2List n hn (pairIdx u v) ++
          canonPairMark3List n hn (pairIdx u v) ++ canonPairMark4List n hn (pairIdx u v)
      else
        canonPathList n hn u v ++ canonPairMark2List n hn (pairIdx u v) ++
          canonPairMark1List n hn (pairIdx u v) ++
          canonPairMark4List n hn (pairIdx u v) ++ canonPairMark3List n hn (pairIdx u v) := rfl

theorem isPairBundle_canon (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) {u v : ℕ} (huv : u ≠ v) :
    let p := pairIdx u v
    IsPairBundle n (cfGraphConfig n hn c) (3 * u) (3 * v) (symEdge c u v)
      (canonPathList n hn u v)
      (if u < v then canonPairMark1List n hn p else canonPairMark2List n hn p)
      (if u < v then canonPairMark2List n hn p else canonPairMark1List n hn p)
      (if u < v then canonPairMark3List n hn p else canonPairMark4List n hn p)
      (if u < v then canonPairMark4List n hn p else canonPairMark3List n hn p) := by
  dsimp only
  let p := pairIdx u v
  have hsym : symEdge c (pairU p) (pairV p) = symEdge c u v := by
    dsimp only [p]; rw [pairU_pairIdx huv, pairV_pairIdx huv]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, symEdge_comm]
  have hget : ∀ i (hi : i < n), (canonPathList n hn u v).getD i 0 =
      cfVertexEquiv n hn (.pairGad p ⟨if u < v then i else n - 1 - i,
        by rw [cfPairSize_eq]; split_ifs <;> omega⟩) := fun i hi => by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [canonPathList_eq, List.length_ofFn]; exact hi)]
    simp [canonPathList_eq, p]
  have hg0 := hget 0 (by omega)
  have hg1 := hget 1 (by omega)
  have hgn1 := hget (n - 1) (by omega)
  have hgn2 := hget (n - 2) (by omega)
  refine ⟨isPathWitness_canonPath n hn c huv, ?_, ?_, ?_, ?_⟩
  · by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      have h1 := isMarkerWitness_canonPairMark1 n hn c p
      convert h1 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark1Att_eq, hsym, h]
      · rw [hg1]; simp [hlt]
      · rw [hg0]; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have h2 := isMarkerWitness_canonPairMark2 n hn c p
      convert h2 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark2Att_eq, hsym, h]
      · rw [hg1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
      · rw [hg0]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp)))
  · by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      have h2 := isMarkerWitness_canonPairMark2 n hn c p
      convert h2 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark2Att_eq, hsym, h]
      · rw [hgn2]; simp [hlt]
      · rw [hgn1]; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have h1 := isMarkerWitness_canonPairMark1 n hn c p
      convert h1 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark1Att_eq, hsym, h]
      · rw [hgn2]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
      · rw [hgn1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
  · by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      have h3 := isMarkerWitness_canonPairMark3 n hn c p
      convert h3 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark3Att_eq, hsym, h]
      · rw [hg0]; simp [hlt]
      · rw [hg1]; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have h4 := isMarkerWitness_canonPairMark4 n hn c p
      convert h4 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark4Att_eq, hsym, h]
      · rw [hg0]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp)))
      · rw [hg1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
  · by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      have h4 := isMarkerWitness_canonPairMark4 n hn c p
      convert h4 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark4Att_eq, hsym, h]
      · rw [hgn1]; simp [hlt]
      · rw [hgn2]; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have h3 := isMarkerWitness_canonPairMark3 n hn c p
      convert h3 using 2
      cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark3Att_eq, hsym, h]
      · rw [hgn1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
      · rw [hgn2]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))

theorem isPairBundle_unique (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) {u v : ℕ} (huv : u ≠ v)
    {adj : Bool} {ps m1 m2 m3 m4 : List ℕ}
    (hb : IsPairBundle n (cfGraphConfig n hn c) (3 * u) (3 * v) adj ps m1 m2 m3 m4) :
    adj = symEdge c u v ∧
    ps ++ m1 ++ m2 ++ m3 ++ m4 = canonPairBundleList n hn u v := by
  obtain ⟨hp, hm1, hm2, hm3, hm4⟩ := hb
  have hps : ps = canonPathList n hn u v := isPathWitness_dom_unique n hn c huv ps hp
  subst hps
  let p := pairIdx u v
  have hget : ∀ i (hi : i < n), (canonPathList n hn u v).getD i 0 =
      cfVertexEquiv n hn (.pairGad p ⟨if u < v then i else n - 1 - i,
        by rw [cfPairSize_eq]; split_ifs <;> omega⟩) := fun i hi => by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [canonPathList_eq, List.length_ofFn]; exact hi)]
    simp [canonPathList_eq, p]
  have hg0 := hget 0 (by omega)
  have hg1 := hget 1 (by omega)
  have hgn1 := hget (n - 1) (by omega)
  have hgn2 := hget (n - 2) (by omega)
  have h0_eq : (canonPathList n hn u v).getD 0 0 =
      (canonPathList n hn u v)[0]'(by simp [canonPathList_eq]; omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [canonPathList_eq]; omega)]
    rfl
  have hadj : adj = symEdge c u v := by
    cases adj
    · simp only [Bool.false_eq_true, ↓reduceIte, h0_eq] at hm3
      exact ((symEdge_false_iff_exists_marker_n2 n hn c huv).mpr ⟨m3, hm3⟩).symm
    · simp only [↓reduceIte, h0_eq] at hm1
      exact ((symEdge_true_iff_exists_marker_n1 n hn c huv).mpr ⟨m1, hm1⟩).symm
  subst hadj
  have hsym : symEdge c (pairU p) (pairV p) = symEdge c u v := by
    dsimp only [p]; rw [pairU_pairIdx huv, pairV_pairIdx huv]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, symEdge_comm]
  refine ⟨rfl, ?_⟩
  dsimp only [canonPairBundleList]
  by_cases hlt : u < v
  · simp only [hlt, ↓reduceIte]
    have h1 : m1 = canonPairMark1List n hn p := isMarkerWitness_pairMark1_unique n hn c p m1 (by
      convert hm1 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark1Att_eq, hsym, h]
      · rw [hg1]; simp [hlt]
      · rw [hg0]; simp [hlt])
    have h2 : m2 = canonPairMark2List n hn p := isMarkerWitness_pairMark2_unique n hn c p m2 (by
      convert hm2 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark2Att_eq, hsym, h]
      · rw [hgn2]; simp [hlt]
      · rw [hgn1]; simp [hlt])
    have h3 : m3 = canonPairMark3List n hn p := isMarkerWitness_pairMark3_unique n hn c p m3 (by
      convert hm3 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark3Att_eq, hsym, h]
      · rw [hg0]; simp [hlt]
      · rw [hg1]; simp [hlt])
    have h4 : m4 = canonPairMark4List n hn p := isMarkerWitness_pairMark4_unique n hn c p m4 (by
      convert hm4 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark4Att_eq, hsym, h]
      · rw [hgn1]; simp [hlt]
      · rw [hgn2]; simp [hlt])
    rw [h1, h2, h3, h4]
  · simp only [hlt, ↓reduceIte]
    have h1 : m1 = canonPairMark2List n hn p := isMarkerWitness_pairMark2_unique n hn c p m1 (by
      convert hm1 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark2Att_eq, hsym, h]
      · rw [hg1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
      · rw [hg0]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp))))
    have h2 : m2 = canonPairMark1List n hn p := isMarkerWitness_pairMark1_unique n hn c p m2 (by
      convert hm2 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark1Att_eq, hsym, h]
      · rw [hgn2]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
      · rw [hgn1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega))))
    have h3 : m3 = canonPairMark4List n hn p := isMarkerWitness_pairMark4_unique n hn c p m3 (by
      convert hm3 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark4Att_eq, hsym, h]
      · rw [hg0]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp)))
      · rw [hg1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega))))
    have h4 : m4 = canonPairMark3List n hn p := isMarkerWitness_pairMark3_unique n hn c p m4 (by
      convert hm4 using 2; cases h : symEdge c u v <;>
        simp only [↓reduceIte, Bool.false_eq_true, pairMark3Att_eq, hsym, h]
      · rw [hgn1]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega)))
      · rw [hgn2]; simp only [hlt, ↓reduceIte]
        exact congrArg (cfVertexEquiv n hn)
          (congrArg (CFVertex.pairGad p) (Fin.ext (by dsimp; omega))))
    rw [h1, h2, h3, h4]

/-- Encoded unique pair-bundle `(if adj then 1 else 0, encode (ps ++ m1 ++ m2 ++ m3 ++ m4))` for
pair `p` in `d`. -/
noncomputable def uniquePairBundle (n : ℕ) (d : RelationalConfiguration Language.graph ℕ)
    (p : ℕ) : ℕ :=
  let _ := Classical.dec
  let a := Nat.nth (isDesig d) (pairU p)
  let b := Nat.nth (isDesig d) (pairV p)
  if h : ∃ adj ps m1 m2 m3 m4, IsPairBundle n d a b adj ps m1 m2 m3 m4 then
    let adj := Classical.choose h
    let h1 := Classical.choose_spec h
    let ps := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let m1 := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let m2 := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let m3 := Classical.choose h4
    let h5 := Classical.choose_spec h4
    let m4 := Classical.choose h5
    Nat.pair (if adj then 1 else 0) (Encodable.encode (ps ++ m1 ++ m2 ++ m3 ++ m4))
  else 0

theorem uniquePairBundle_eq_of_unique {n : ℕ} {d : RelationalConfiguration Language.graph ℕ}
    {p : ℕ} {adj : Bool} {L : List ℕ}
    (hex : ∃ adj' ps m1 m2 m3 m4,
      IsPairBundle n d (Nat.nth (isDesig d) (pairU p)) (Nat.nth (isDesig d) (pairV p))
        adj' ps m1 m2 m3 m4)
    (huniq : ∀ adj' ps m1 m2 m3 m4,
      IsPairBundle n d (Nat.nth (isDesig d) (pairU p)) (Nat.nth (isDesig d) (pairV p))
        adj' ps m1 m2 m3 m4 →
      adj' = adj ∧ ps ++ m1 ++ m2 ++ m3 ++ m4 = L) :
    uniquePairBundle n d p = Nat.pair (if adj then 1 else 0) (Encodable.encode L) := by
  dsimp only [uniquePairBundle]
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))))
  obtain ⟨ha, hl⟩ := huniq _ _ _ _ _ _ hspec
  congr 1
  · rw [ha]; cases adj <;> simp
  · exact congrArg Encodable.encode hl

private def evenSub (pref : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).map fun k => pref.getD (2 * k) 0

private theorem primrec_evenSub : Primrec (fun p : List ℕ × ℕ => evenSub p.1 p.2) := by
  have hstep : Primrec (fun q : (List ℕ × ℕ) × (ℕ × List ℕ) =>
      q.2.2 ++ [q.1.1.getD (2 * q.2.1) 0]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp
        (primrec_getD.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp Primrec.snd))))
        (.const []))
  have hrec : ∀ (pref : List ℕ) (m : ℕ),
      @Nat.rec (fun _ => List ℕ) [] (fun n IH => IH ++ [pref.getD (2 * n) 0]) m =
        evenSub pref m := fun pref m => by
    dsimp only [evenSub]
    induction m with
    | zero => rfl
    | succ k ih => dsimp only; rw [List.range_succ, List.map_append, List.map_singleton, ih]
  exact (Primrec.nat_rec' Primrec.snd (.const []) hstep.to₂).of_eq fun ⟨pref, m⟩ => hrec pref m

private theorem evenSub_map_join2 (O f : ℕ → ℕ) (M K : ℕ) (hMK : 2 * M ≤ K) :
    evenSub ((List.range K).map (join2 O f)) M = (List.range M).map O := by
  apply List.ext_getElem (by simp [evenSub])
  intro i hi _
  simp only [evenSub, List.getElem_map, List.getElem_range]
  have hlt : 2 * i < K := by simp only [evenSub, List.length_map, List.length_range] at hi; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, join2_even]

private def domMarkBound (q : ℕ × ℕ) : ℕ :=
  max (2 * q.1 + 2)
    (2 * pairAdjBound (q.2.unpair.1 :: q.2.unpair.2.unpair.2.unpair.1 ::
      q.2.unpair.2.unpair.2.unpair.2 :: Denumerable.ofNat (List ℕ) q.2.unpair.2.unpair.1) + 2)

private theorem primrec_domMarkBound : Primrec domMarkBound := by
  have pv := @Primrec.fst ℕ ℕ _ _
  have pc := @Primrec.snd ℕ ℕ _ _
  have pa := primrec_unpairL.comp pc
  have pr1 := primrec_unpairR.comp pc
  have pws := (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pr1)
  have pr2 := primrec_unpairR.comp pr1
  have pu1 := primrec_unpairL.comp pr2
  have pu2 := primrec_unpairR.comp pr2
  have h := Primrec.nat_max.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) pv) (.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pairAdjBound.comp (Primrec.list_cons.comp pa
        (Primrec.list_cons.comp pu1 (Primrec.list_cons.comp pu2 pws))))) (.const 2))
  exact h.of_eq fun q => by rw [domMarkBound]

private def domMarkCheck (n : ℕ) (q : ℕ × ℕ × List ℕ) : Bool :=
  decide (q.2.1.unpair.1 = q.2.2.getD (2 * q.1 + 1) 0) &&
    markerCheck n q.2.1.unpair.1
      (Denumerable.ofNat (List ℕ) q.2.1.unpair.2.unpair.1)
      q.2.1.unpair.2.unpair.2.unpair.1 q.2.1.unpair.2.unpair.2.unpair.2
      (evenSub q.2.2 (pairAdjBound (q.2.1.unpair.1 :: q.2.1.unpair.2.unpair.2.unpair.1 ::
        q.2.1.unpair.2.unpair.2.unpair.2 :: Denumerable.ofNat (List ℕ) q.2.1.unpair.2.unpair.1)))

private theorem primrec_domMarkCheck (n : ℕ) : Primrec (domMarkCheck n) := by
  have pv := @Primrec.fst ℕ (ℕ × List ℕ) _ _
  have pc := Primrec.fst.comp (@Primrec.snd ℕ (ℕ × List ℕ) _ _)
  have pp := Primrec.snd.comp (@Primrec.snd ℕ (ℕ × List ℕ) _ _)
  have pa := primrec_unpairL.comp pc
  have pr1 := primrec_unpairR.comp pc
  have pws := (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pr1)
  have pr2 := primrec_unpairR.comp pr1
  have pu1 := primrec_unpairL.comp pr2
  have pu2 := primrec_unpairR.comp pr2
  have pbd := primrec_pairAdjBound.comp (Primrec.list_cons.comp pa
    (Primrec.list_cons.comp pu1 (Primrec.list_cons.comp pu2 pws)))
  have h1 := primrec_decide_eq pa (primrec_getD.comp (Primrec.pair pp
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) pv))))
  have h2 := primrec_markerCheck.comp (Primrec.pair
    (Primrec.pair (Primrec.pair (Primrec.pair (.const n) pa) pws) (Primrec.pair pu1 pu2))
    (primrec_evenSub.comp (Primrec.pair pp pbd)))
  exact (Primrec.and.comp h1 h2).of_eq fun q => by rw [domMarkCheck]

theorem isTuringOpOn_uniqueDomMark (n : ℕ) (hn : 4 ≤ n) :
    IsTuringOpOn (cfIsoDiagSet n hn) (fun O v =>
      Encodable.encode (uniqueDomMark n (ofAtomicDiag (L := Language.graph) O) v)) := by
  let S2 := (fun O => join2 O (fun v =>
    Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) v)) '' cfIsoDiagSet n hn
  have hjoin := (IsTuringOpOn.id (cfIsoDiagSet n hn)).join2 (isTuringOpOn_cfDomNth n hn)
  have hB : Computable domMarkBound := primrec_domMarkBound.to_comp
  have hP : Computable (domMarkCheck n) := (primrec_domMarkCheck n).to_comp
  have hP_iff : ∀ O ∈ cfIsoDiagSet n hn, ∀ v code,
      domMarkCheck n (v, code, (List.range (domMarkBound (v, code))).map
        (join2 O (fun w => Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) w))) = true ↔
      code.unpair.1 = Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) v ∧
      markerCheck n code.unpair.1 (Denumerable.ofNat (List ℕ) code.unpair.2.unpair.1)
        code.unpair.2.unpair.2.unpair.1 code.unpair.2.unpair.2.unpair.2
        ((List.range (pairAdjBound (code.unpair.1 :: code.unpair.2.unpair.2.unpair.1 ::
          code.unpair.2.unpair.2.unpair.2 ::
          Denumerable.ofNat (List ℕ) code.unpair.2.unpair.1))).map O) = true := by
    intro O _ v code
    dsimp only [domMarkCheck]
    have hlt1 : 2 * v + 1 < domMarkBound (v, code) := by dsimp [domMarkBound]; omega
    have hle2 : 2 * pairAdjBound (code.unpair.1 :: code.unpair.2.unpair.2.unpair.1 ::
        code.unpair.2.unpair.2.unpair.2 ::
        Denumerable.ofNat (List ℕ) code.unpair.2.unpair.1) ≤ domMarkBound (v, code) := by
      dsimp [domMarkBound]; omega
    rw [evenSub_map_join2 _ _ _ _ hle2, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt1), List.getElem_range]
    simp [Option.map_some, Option.getD_some, join2_odd]
  have htot : ∀ Q ∈ S2, ∀ v,
      ∃ code, domMarkCheck n (v, code, (List.range (domMarkBound (v, code))).map Q) = true := by
    rintro _ ⟨O, hO, rfl⟩ v
    obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
    let d := π • cfGraphConfig n hn c
    have hd : IsSimpleGraph d := (cfGraphConfig_mem_allGraphs n hn c).restrict (⇑π⁻¹)
    have hinf : {u | isDesig d u}.Infinite := by
      simpa [d, ofAtomicDiag_atomicDiag] using infinite_isDesig_of_mem_cfIsoDiagSet hO
    have hmem : isDesig d (Nat.nth (isDesig d) v) := Nat.nth_mem_of_infinite hinf v
    have hmem0 := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl
      (π⁻¹ (Nat.nth (isDesig d) v))).mpr (by simpa [d] using hmem)
    rw [isDesig_cfGraphConfig_iff] at hmem0
    let w₀ := (π⁻¹ (Nat.nth (isDesig d) v)) / 3
    have hw0 : π (3 * w₀) = Nat.nth (isDesig d) v := by
      have : 3 * w₀ = π⁻¹ (Nat.nth (isDesig d) v) := by omega
      rw [this]; simp
    have hmw : IsMarkerWitness d n (Nat.nth (isDesig d) v) ((canonDomMarkList n hn w₀).map π) := by
      rw [← hw0]
      exact (isMarkerWitness_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl n (3 * w₀)
        (canonDomMarkList n hn w₀)).mp (isMarkerWitness_canonDomMark n hn c w₀)
    obtain ⟨hl, hndw, h1, h2, h3, h4, u₁, u₂, hu⟩ := hmw
    let code := Nat.pair (Nat.nth (isDesig d) v)
      (Nat.pair (Encodable.encode ((canonDomMarkList n hn w₀).map π)) (Nat.pair u₁ u₂))
    refine ⟨code, ?_⟩
    rw [hP_iff _ hO v code]
    simp only [code, d, Nat.unpair_pair, Denumerable.ofNat_encode, ofAtomicDiag_atomicDiag,
      true_and]
    exact (markerCheck_eq_true_iff hd hn le_rfl).mpr ⟨hl, hndw, h1, h2, h3, h4, hu⟩
  have hfind := IsTuringOpOn.of_prefix_rfind hB hP htot
  have hpost : Computable (fun code : ℕ => code.unpair.2.unpair.1) :=
    (primrec_unpairL.comp primrec_unpairR).to_comp
  refine ((hfind.postcomp_computable hpost).comp hjoin (Set.mapsTo_image _ _)).congr
    fun O hO v => ?_
  have hQ : join2 O (fun w => Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) w) ∈ S2 :=
    ⟨O, hO, rfl⟩
  have hex := htot _ hQ v
  dsimp only [Function.comp_apply, id_eq]
  simp only [hex, ↓reduceDIte]
  have hspec := (hP_iff O hO v _).mp (@Nat.find_spec _ (fun _ => Classical.dec _) hex)
  generalize @Nat.find _ (fun _ => Classical.dec _) hex = N at hspec ⊢
  obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
  let d := π • cfGraphConfig n hn c
  have hd : IsSimpleGraph d := (cfGraphConfig_mem_allGraphs n hn c).restrict (⇑π⁻¹)
  rw [ofAtomicDiag_atomicDiag] at hspec ⊢
  obtain ⟨ha_eq, hmk⟩ := hspec
  have hmk' := (markerCheck_eq_true_iff hd hn le_rfl).mp hmk
  let ws := Denumerable.ofNat (List ℕ) N.unpair.2.unpair.1
  have hws : IsMarkerWitness d n (Nat.nth (isDesig d) v) ws := by
    rw [← ha_eq]
    exact ⟨hmk'.1, hmk'.2.1, hmk'.2.2.1, hmk'.2.2.2.1, hmk'.2.2.2.2.1, hmk'.2.2.2.2.2.1,
      _, _, hmk'.2.2.2.2.2.2⟩
  have huniq : ∀ ws', IsMarkerWitness d n (Nat.nth (isDesig d) v) ws' → ws' = ws := by
    intro ws' hws'
    have hinf : {u | isDesig d u}.Infinite := by
      simpa [d, ofAtomicDiag_atomicDiag] using infinite_isDesig_of_mem_cfIsoDiagSet hO
    have hmem0 := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl
      (π⁻¹ (Nat.nth (isDesig d) v))).mpr (by simpa [d] using Nat.nth_mem_of_infinite hinf v)
    rw [isDesig_cfGraphConfig_iff] at hmem0
    let w₀ := (π⁻¹ (Nat.nth (isDesig d) v)) / 3
    have hw0 : π (3 * w₀) = Nat.nth (isDesig d) v := by
      have : 3 * w₀ = π⁻¹ (Nat.nth (isDesig d) v) := by omega
      rw [this]; simp
    have h1 := isMarkerWitness_dom_unique n hn c w₀ (ws.map (⇑π⁻¹)) (by
      have := (isMarkerWitness_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl n (3 * w₀)
        (ws.map (⇑π⁻¹))).mpr
      rw [hw0] at this; exact this (by simpa [List.map_map] using hws))
    have h2 := isMarkerWitness_dom_unique n hn c w₀ (ws'.map (⇑π⁻¹)) (by
      have := (isMarkerWitness_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl n (3 * w₀)
        (ws'.map (⇑π⁻¹))).mpr
      rw [hw0] at this; exact this (by simpa [List.map_map] using hws'))
    have h3 := congrArg (List.map π) (h2.trans h1.symm)
    simpa [List.map_map] using h3
  have hex_w : ∃ ws', IsMarkerWitness d n (Nat.nth (isDesig d) v) ws' := ⟨ws, hws⟩
  dsimp only [uniqueDomMark]
  rw [dite_eq_left hex_w, huniq _ (Classical.choose_spec hex_w)]
  simp [ws]

/-! #### Balanced-tree helpers for `isTuringOpOn_uniquePairBundle` -/

private def bundleVertsG (g : ℕ) : List ℕ :=
  g.unpair.2.unpair.1 :: g.unpair.2.unpair.2 :: Denumerable.ofNat (List ℕ) g.unpair.1

private theorem primrec_bundleVertsG : Primrec bundleVertsG :=
  Primrec.list_cons.comp (primrec_unpairL.comp primrec_unpairR)
    (Primrec.list_cons.comp (primrec_unpairR.comp primrec_unpairR)
      ((Primrec.ofNat (List ℕ)).comp primrec_unpairL))

private def bundleAllVerts (code : ℕ) : List ℕ :=
  let cL := code.unpair.1; let cR := code.unpair.2
  cL.unpair.1.unpair.1 :: cL.unpair.1.unpair.2 ::
    Denumerable.ofNat (List ℕ) cL.unpair.2.unpair.2 ++
    bundleVertsG cR.unpair.1.unpair.1 ++ bundleVertsG cR.unpair.1.unpair.2 ++
    bundleVertsG cR.unpair.2.unpair.1 ++ bundleVertsG cR.unpair.2.unpair.2

private theorem primrec_bundleAllVerts : Primrec bundleAllVerts := by
  have pcL : Primrec (fun c : ℕ => c.unpair.1) := primrec_unpairL
  have pcR : Primrec (fun c : ℕ => c.unpair.2) := primrec_unpairR
  have pa := primrec_unpairL.comp (primrec_unpairL.comp pcL)
  have pb := primrec_unpairR.comp (primrec_unpairL.comp pcL)
  have pps := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp (primrec_unpairR.comp pcL))
  have pg1 := primrec_bundleVertsG.comp (primrec_unpairL.comp (primrec_unpairL.comp pcR))
  have pg2 := primrec_bundleVertsG.comp (primrec_unpairR.comp (primrec_unpairL.comp pcR))
  have pg3 := primrec_bundleVertsG.comp (primrec_unpairL.comp (primrec_unpairR.comp pcR))
  have pg4 := primrec_bundleVertsG.comp (primrec_unpairR.comp (primrec_unpairR.comp pcR))
  have h := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_cons.comp pa (Primrec.list_cons.comp pb pps))
      pg1) pg2) pg3) pg4
  exact h.of_eq fun c => by rw [bundleAllVerts]

private def bundleMarkCheck (m att g : ℕ) (ep : List ℕ) : Bool :=
  markerCheck m att (Denumerable.ofNat (List ℕ) g.unpair.1)
    g.unpair.2.unpair.1 g.unpair.2.unpair.2 ep

private theorem primrec_bundleMarkCheck (m : ℕ) :
    Primrec (fun q : (ℕ × ℕ) × List ℕ => bundleMarkCheck m q.1.1 q.1.2 q.2) := by
  let T := (ℕ × ℕ) × List ℕ
  have patt : Primrec (fun q : T => q.1.1) := Primrec.fst.comp Primrec.fst
  have pg : Primrec (fun q : T => q.1.2) := Primrec.snd.comp Primrec.fst
  have pep : Primrec (fun q : T => q.2) := Primrec.snd
  have pm := (Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp pg)
  have pu1 := primrec_unpairL.comp (primrec_unpairR.comp pg)
  have pu2 := primrec_unpairR.comp (primrec_unpairR.comp pg)
  exact primrec_markerCheck.comp (Primrec.pair
    (Primrec.pair (Primrec.pair (Primrec.pair (.const m) patt) pm) (Primrec.pair pu1 pu2)) pep)

private def bundleCheckA (n p cL : ℕ) (pref ep : List ℕ) : Bool :=
  let a := cL.unpair.1.unpair.1; let b := cL.unpair.1.unpair.2
  let ps := Denumerable.ofNat (List ℕ) cL.unpair.2.unpair.2
  decide (a = pref.getD (2 * pairU p + 1) 0) &&
    decide (b = pref.getD (2 * pairV p + 1) 0) &&
    pathCheck n a b ps ep

private theorem primrec_bundleCheckA (n : ℕ) :
    Primrec (fun q : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      bundleCheckA n q.1.1 q.1.2 q.2.1 q.2.2) := by
  let T := (ℕ × ℕ) × (List ℕ × List ℕ)
  have pp : Primrec (fun q : T => q.1.1) := Primrec.fst.comp Primrec.fst
  have pcL : Primrec (fun q : T => q.1.2) := Primrec.snd.comp Primrec.fst
  have ppref : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
  have pep : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
  have pa := primrec_unpairL.comp (primrec_unpairL.comp pcL)
  have pb := primrec_unpairR.comp (primrec_unpairL.comp pcL)
  have pps := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp (primrec_unpairR.comp pcL))
  have h1 := primrec_decide_eq pa (primrec_getD.comp (Primrec.pair ppref
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (primrec_pairU.comp pp)))))
  have h2 := primrec_decide_eq pb (primrec_getD.comp (Primrec.pair ppref
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (primrec_pairV.comp pp)))))
  have h3 := (primrec_pathCheck n).comp (Primrec.pair (Primrec.pair (Primrec.pair pa pb) pps) pep)
  exact (Primrec.and.comp (Primrec.and.comp h1 h2) h3).of_eq fun q => by
    rw [bundleCheckA]

private def bundleCheckB (n cL cR : ℕ) (ep : List ℕ) : Bool :=
  let adj := decide (cL.unpair.2.unpair.1 % 2 = 1)
  let ps := Denumerable.ofNat (List ℕ) cL.unpair.2.unpair.2
  bundleMarkCheck (n + 1) (if adj then ps.getD 0 0 else ps.getD 1 0) cR.unpair.1.unpair.1 ep &&
  bundleMarkCheck (n + 1) (if adj then ps.getD (n - 1) 0 else ps.getD (n - 2) 0)
    cR.unpair.1.unpair.2 ep &&
  bundleMarkCheck (n + 2) (if adj then ps.getD 1 0 else ps.getD 0 0) cR.unpair.2.unpair.1 ep &&
  bundleMarkCheck (n + 2) (if adj then ps.getD (n - 2) 0 else ps.getD (n - 1) 0)
    cR.unpair.2.unpair.2 ep

private theorem primrec_bundleCheckB (n : ℕ) :
    Primrec (fun q : (ℕ × ℕ) × List ℕ => bundleCheckB n q.1.1 q.1.2 q.2) := by
  let T := (ℕ × ℕ) × List ℕ
  have pcL : Primrec (fun q : T => q.1.1) := Primrec.fst.comp Primrec.fst
  have pcR : Primrec (fun q : T => q.1.2) := Primrec.snd.comp Primrec.fst
  have pep : Primrec (fun q : T => q.2) := Primrec.snd
  have padj := primrec_decide_eq
    (Primrec.nat_mod.comp (primrec_unpairL.comp (primrec_unpairR.comp pcL)) (.const 2)) (.const 1)
  have padjP := Primrec.eq.comp padj (.const true)
  have pps := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp (primrec_unpairR.comp pcL))
  let psAt := fun k => primrec_getD.comp (Primrec.pair pps (.const k))
  have pg1 := primrec_unpairL.comp (primrec_unpairL.comp pcR)
  have pg2 := primrec_unpairR.comp (primrec_unpairL.comp pcR)
  have pg3 := primrec_unpairL.comp (primrec_unpairR.comp pcR)
  have pg4 := primrec_unpairR.comp (primrec_unpairR.comp pcR)
  have h1 := (primrec_bundleMarkCheck (n + 1)).comp
    (Primrec.pair (Primrec.pair (Primrec.ite padjP (psAt 0) (psAt 1)) pg1) pep)
  have h2 := (primrec_bundleMarkCheck (n + 1)).comp
    (Primrec.pair (Primrec.pair (Primrec.ite padjP (psAt (n - 1)) (psAt (n - 2))) pg2) pep)
  have h3 := (primrec_bundleMarkCheck (n + 2)).comp
    (Primrec.pair (Primrec.pair (Primrec.ite padjP (psAt 1) (psAt 0)) pg3) pep)
  have h4 := (primrec_bundleMarkCheck (n + 2)).comp
    (Primrec.pair (Primrec.pair (Primrec.ite padjP (psAt (n - 2)) (psAt (n - 1))) pg4) pep)
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4).of_eq fun q => by
    rw [bundleCheckB]

private def bundleCheck (n p code : ℕ) (pref : List ℕ) : Bool :=
  let ep := evenSub pref (pairAdjBound (bundleAllVerts code))
  bundleCheckA n p code.unpair.1 pref ep &&
    bundleCheckB n code.unpair.1 code.unpair.2 ep

private theorem primrec_bundleCheck (n : ℕ) :
    Primrec (fun q : ℕ × ℕ × List ℕ => bundleCheck n q.1 q.2.1 q.2.2) := by
  let T := ℕ × ℕ × List ℕ
  have pp : Primrec (fun q : T => q.1) := Primrec.fst
  have pc : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
  have ppref : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
  have pcL := primrec_unpairL.comp pc
  have pcR := primrec_unpairR.comp pc
  have pep := primrec_evenSub.comp
    (Primrec.pair ppref (primrec_pairAdjBound.comp (primrec_bundleAllVerts.comp pc)))
  have hA := (primrec_bundleCheckA n).comp
    (Primrec.pair (Primrec.pair pp pcL) (Primrec.pair ppref pep))
  have hB := (primrec_bundleCheckB n).comp (Primrec.pair (Primrec.pair pcL pcR) pep)
  exact (Primrec.and.comp hA hB).of_eq fun q => by
    rw [bundleCheck]

private def bundleExtract (code : ℕ) : ℕ :=
  let cL := code.unpair.1; let cR := code.unpair.2
  let adj := if cL.unpair.2.unpair.1 % 2 = 1 then 1 else 0
  let ps := Denumerable.ofNat (List ℕ) cL.unpair.2.unpair.2
  let m1 := Denumerable.ofNat (List ℕ) cR.unpair.1.unpair.1.unpair.1
  let m2 := Denumerable.ofNat (List ℕ) cR.unpair.1.unpair.2.unpair.1
  let m3 := Denumerable.ofNat (List ℕ) cR.unpair.2.unpair.1.unpair.1
  let m4 := Denumerable.ofNat (List ℕ) cR.unpair.2.unpair.2.unpair.1
  Nat.pair adj (Encodable.encode (ps ++ m1 ++ m2 ++ m3 ++ m4))

private theorem primrec_bundleExtract : Primrec bundleExtract := by
  have pcL : Primrec (fun c : ℕ => c.unpair.1) := primrec_unpairL
  have pcR : Primrec (fun c : ℕ => c.unpair.2) := primrec_unpairR
  have padj := Primrec.ite (Primrec.eq.comp
    (Primrec.nat_mod.comp (primrec_unpairL.comp (primrec_unpairR.comp pcL)) (.const 2))
    (.const 1)) (.const 1) (.const 0)
  have pps := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp (primrec_unpairR.comp pcL))
  have pm1 := (Primrec.ofNat (List ℕ)).comp
    (primrec_unpairL.comp (primrec_unpairL.comp (primrec_unpairL.comp pcR)))
  have pm2 := (Primrec.ofNat (List ℕ)).comp
    (primrec_unpairL.comp (primrec_unpairR.comp (primrec_unpairL.comp pcR)))
  have pm3 := (Primrec.ofNat (List ℕ)).comp
    (primrec_unpairL.comp (primrec_unpairL.comp (primrec_unpairR.comp pcR)))
  have pm4 := (Primrec.ofNat (List ℕ)).comp
    (primrec_unpairL.comp (primrec_unpairR.comp (primrec_unpairR.comp pcR)))
  have h := (Primrec.encode.of_eq fun _ => rfl).comp (Primrec.pair padj (Primrec.encode.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp pps pm1) pm2) pm3) pm4)))
  exact h.of_eq fun c => by rw [bundleExtract]; rfl

private def bundleBound (q : ℕ × ℕ) : ℕ :=
  max (2 * pairV q.1 + 2) (2 * pairAdjBound (bundleAllVerts q.2) + 2)

private theorem primrec_bundleBound : Primrec bundleBound := by
  have h := Primrec.nat_max.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pairV.comp (@Primrec.fst ℕ ℕ _ _))) (.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pairAdjBound.comp (primrec_bundleAllVerts.comp (@Primrec.snd ℕ ℕ _ _))))
      (.const 2))
  exact h.of_eq fun q => by rw [bundleBound]

private def bundleCheckU (n : ℕ) (q : ℕ × ℕ × List ℕ) : Bool :=
  bundleCheck n q.1 q.2.1 q.2.2

private theorem primrec_bundleCheckU (n : ℕ) : Primrec (bundleCheckU n) :=
  (primrec_bundleCheck n).of_eq fun q => by rw [bundleCheckU]

private theorem pairAdjBound_mono {L₁ L₂ : List ℕ} (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    pairAdjBound L₁ ≤ pairAdjBound L₂ := by
  have hrow : ∀ x ∈ L₂, ∀ m, m ≤ L₁.length → pairAdjBoundRow L₁ x m ≤ pairAdjBound L₂ := by
    intro x hx m
    induction m with
    | zero => intro _; simp [pairAdjBoundRow_zero]
    | succ k ih =>
      intro hk
      rw [pairAdjBoundRow_succ]
      refine max_le (ih (by omega)) ?_
      have hy : L₁.getD k 0 ∈ L₂ := hsub _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _)
      exact Nat.succ_le_of_lt (atomAdjCode_lt_pairAdjBound_of_mem hx hy)
  have haux : ∀ m, m ≤ L₁.length → pairAdjBoundAux L₁ m ≤ pairAdjBound L₂ := by
    intro m; induction m with
    | zero => intro _; simp [pairAdjBoundAux_zero]
    | succ k ih =>
      intro hk
      rw [pairAdjBoundAux_succ]
      refine max_le (ih (by omega)) ?_
      have hx : L₁.getD k 0 ∈ L₂ := hsub _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _)
      exact hrow _ hx L₁.length le_rfl
  exact haux L₁.length le_rfl

private theorem pairAdjBound_of_g {a g : ℕ} {L : List ℕ}
    (ha : a ∈ L) (hg : ∀ x ∈ bundleVertsG g, x ∈ L) :
    pairAdjBound (a :: g.unpair.2.unpair.1 :: g.unpair.2.unpair.2 ::
      Denumerable.ofNat (List ℕ) g.unpair.1) ≤ pairAdjBound L :=
  pairAdjBound_mono fun x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ha
    · exact hg _ (List.mem_cons_self)
    · exact hg _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem mem_bundleAllVerts_g1 (code x : ℕ)
    (hx : x ∈ bundleVertsG code.unpair.2.unpair.1.unpair.1) : x ∈ bundleAllVerts code := by
  dsimp only [bundleAllVerts]; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))

private theorem mem_bundleAllVerts_g2 (code x : ℕ)
    (hx : x ∈ bundleVertsG code.unpair.2.unpair.1.unpair.2) : x ∈ bundleAllVerts code := by
  dsimp only [bundleAllVerts]; simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr hx))

private theorem mem_bundleAllVerts_g3 (code x : ℕ)
    (hx : x ∈ bundleVertsG code.unpair.2.unpair.2.unpair.1) : x ∈ bundleAllVerts code := by
  dsimp only [bundleAllVerts]; simp only [List.mem_append]
  exact Or.inl (Or.inr hx)

private theorem mem_bundleAllVerts_g4 (code x : ℕ)
    (hx : x ∈ bundleVertsG code.unpair.2.unpair.2.unpair.2) : x ∈ bundleAllVerts code := by
  dsimp only [bundleAllVerts]; simp only [List.mem_append]
  exact Or.inr hx

theorem isTuringOpOn_uniquePairBundle (n : ℕ) (hn : 4 ≤ n) :
    IsTuringOpOn (cfIsoDiagSet n hn) (fun O p =>
      uniquePairBundle n (ofAtomicDiag (L := Language.graph) O) p) := by
  let S2 := (fun O => join2 O (fun v =>
    Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) v)) '' cfIsoDiagSet n hn
  have hjoin := (IsTuringOpOn.id (cfIsoDiagSet n hn)).join2 (isTuringOpOn_cfDomNth n hn)
  have hB : Computable bundleBound := primrec_bundleBound.to_comp
  have hP : Computable (bundleCheckU n) := (primrec_bundleCheckU n).to_comp
  have hP_sound : ∀ O ∈ cfIsoDiagSet n hn, ∀ p code,
      bundleCheckU n (p, code, (List.range (bundleBound (p, code))).map
        (join2 O (fun w => Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) w))) = true →
      let d := ofAtomicDiag (L := Language.graph) O
      let cL := code.unpair.1; let cR := code.unpair.2
      IsPairBundle n d (Nat.nth (isDesig d) (pairU p)) (Nat.nth (isDesig d) (pairV p))
        (decide (cL.unpair.2.unpair.1 % 2 = 1))
        (Denumerable.ofNat (List ℕ) cL.unpair.2.unpair.2)
        (Denumerable.ofNat (List ℕ) cR.unpair.1.unpair.1.unpair.1)
        (Denumerable.ofNat (List ℕ) cR.unpair.1.unpair.2.unpair.1)
        (Denumerable.ofNat (List ℕ) cR.unpair.2.unpair.1.unpair.1)
        (Denumerable.ofNat (List ℕ) cR.unpair.2.unpair.2.unpair.1) := by
    intro O hO p code hchk
    obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
    let d := π • cfGraphConfig n hn c
    have hd : IsSimpleGraph d := (cfGraphConfig_mem_allGraphs n hn c).restrict (⇑π⁻¹)
    have hlt_u : 2 * pairU p + 1 < bundleBound (p, code) := by
      have := pairU_lt_pairV p; dsimp [bundleBound]; omega
    have hlt_v : 2 * pairV p + 1 < bundleBound (p, code) := by dsimp [bundleBound]; omega
    have hle_e : 2 * pairAdjBound (bundleAllVerts code) ≤ bundleBound (p, code) := by
      dsimp [bundleBound]; omega
    dsimp only [bundleCheckU, bundleCheck] at hchk
    rw [evenSub_map_join2 _ _ _ _ hle_e, Bool.and_eq_true] at hchk
    obtain ⟨hA_c, hB_c⟩ := hchk
    dsimp only [bundleCheckA] at hA_c
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt_u),
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt_v),
      List.getElem_range, List.getElem_range] at hA_c
    simp only [Option.map_some, Option.getD_some, join2_odd, ofAtomicDiag_atomicDiag,
      Bool.and_eq_true, decide_eq_true_eq] at hA_c
    obtain ⟨⟨ha_eq, hb_eq⟩, hp_c⟩ := hA_c
    dsimp only [bundleCheckB, bundleMarkCheck] at hB_c
    simp only [Bool.and_eq_true] at hB_c
    obtain ⟨⟨⟨hm1_c, hm2_c⟩, hm3_c⟩, hm4_c⟩ := hB_c
    simp only [ofAtomicDiag_atomicDiag]
    have hbd_p : pairAdjBound (code.unpair.1.unpair.1.unpair.1 :: code.unpair.1.unpair.1.unpair.2 ::
        Denumerable.ofNat (List ℕ) code.unpair.1.unpair.2.unpair.2) ≤
        pairAdjBound (bundleAllVerts code) :=
      pairAdjBound_mono fun x hx => by
        dsimp only [bundleAllVerts]; simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with rfl | rfl | hx
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hx)))))
    have hp_w : IsPathWitness d n code.unpair.1.unpair.1.unpair.1 code.unpair.1.unpair.1.unpair.2
        (Denumerable.ofNat (List ℕ) code.unpair.1.unpair.2.unpair.2) :=
      (pathCheck_eq_true_iff hd hn hbd_p).mp hp_c
    have hps_len : (Denumerable.ofNat (List ℕ) code.unpair.1.unpair.2.unpair.2).length = n := hp_w.1
    have hget_mem : ∀ k, k < n →
        (Denumerable.ofNat (List ℕ) code.unpair.1.unpair.2.unpair.2).getD k 0 ∈
          bundleAllVerts code := by
      intro k hk
      dsimp only [bundleAllVerts]; simp only [List.mem_append, List.mem_cons]
      left; left; left; left; right; right
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    have hmk1 := (markerCheck_eq_true_iff hd (by omega)
      (pairAdjBound_of_g (by split_ifs <;> exact hget_mem _ (by omega))
        (mem_bundleAllVerts_g1 code))).mp hm1_c
    have hmk2 := (markerCheck_eq_true_iff hd (by omega)
      (pairAdjBound_of_g (by split_ifs <;> exact hget_mem _ (by omega))
        (mem_bundleAllVerts_g2 code))).mp hm2_c
    have hmk3 := (markerCheck_eq_true_iff hd (by omega)
      (pairAdjBound_of_g (by split_ifs <;> exact hget_mem _ (by omega))
        (mem_bundleAllVerts_g3 code))).mp hm3_c
    have hmk4 := (markerCheck_eq_true_iff hd (by omega)
      (pairAdjBound_of_g (by split_ifs <;> exact hget_mem _ (by omega))
        (mem_bundleAllVerts_g4 code))).mp hm4_c
    rw [← ha_eq, ← hb_eq]
    exact ⟨hp_w,
      ⟨hmk1.1, hmk1.2.1, hmk1.2.2.1, hmk1.2.2.2.1, hmk1.2.2.2.2.1, hmk1.2.2.2.2.2.1, _, _,
        hmk1.2.2.2.2.2.2⟩,
      ⟨hmk2.1, hmk2.2.1, hmk2.2.2.1, hmk2.2.2.2.1, hmk2.2.2.2.2.1, hmk2.2.2.2.2.2.1, _, _,
        hmk2.2.2.2.2.2.2⟩,
      ⟨hmk3.1, hmk3.2.1, hmk3.2.2.1, hmk3.2.2.2.1, hmk3.2.2.2.2.1, hmk3.2.2.2.2.2.1, _, _,
        hmk3.2.2.2.2.2.2⟩,
      ⟨hmk4.1, hmk4.2.1, hmk4.2.2.1, hmk4.2.2.2.1, hmk4.2.2.2.2.1, hmk4.2.2.2.2.2.1, _, _,
        hmk4.2.2.2.2.2.2⟩⟩
  have htot : ∀ Q ∈ S2, ∀ p,
      ∃ code, bundleCheckU n (p, code, (List.range (bundleBound (p, code))).map Q) = true := by
    rintro _ ⟨O, hO, rfl⟩ p
    obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
    let d := π • cfGraphConfig n hn c
    have hd : IsSimpleGraph d := (cfGraphConfig_mem_allGraphs n hn c).restrict (⇑π⁻¹)
    have hinf : {u | isDesig d u}.Infinite := by
      simpa [d, ofAtomicDiag_atomicDiag] using infinite_isDesig_of_mem_cfIsoDiagSet hO
    let a := Nat.nth (isDesig d) (pairU p)
    let b := Nat.nth (isDesig d) (pairV p)
    have ha_m0 := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (π⁻¹ a)).mpr
      (by simpa [d, a] using Nat.nth_mem_of_infinite hinf (pairU p))
    have hb_m0 := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (π⁻¹ b)).mpr
      (by simpa [d, b] using Nat.nth_mem_of_infinite hinf (pairV p))
    rw [isDesig_cfGraphConfig_iff] at ha_m0 hb_m0
    let u₀ := (π⁻¹ a) / 3; let v₀ := (π⁻¹ b) / 3
    have hu0 : π (3 * u₀) = a := by
      have : 3 * u₀ = π⁻¹ a := by omega
      rw [this]; simp
    have hv0 : π (3 * v₀) = b := by
      have : 3 * v₀ = π⁻¹ b := by omega
      rw [this]; simp
    have huv0 : u₀ ≠ v₀ := by
      intro heq
      have hab : a = b := by rw [← hu0, ← hv0, heq]
      have hlt := pairU_lt_pairV p
      have := (Nat.nth_strictMono hinf).injective hab
      omega
    have hbun := (isPairBundle_of_perm_smul hn (c := cfGraphConfig n hn c) (f := π) rfl
      (3 * u₀) (3 * v₀) _ _ _ _ _ _).mp (isPairBundle_canon n hn c huv0)
    rw [hu0, hv0] at hbun
    obtain ⟨hpw, ⟨l1, n1, a1, b1, c1, d1, u11, u12, e1⟩,
      ⟨l2, n2, a2, b2, c2, d2, u21, u22, e2⟩,
      ⟨l3, n3, a3, b3, c3, d3, u31, u32, e3⟩,
      ⟨l4, n4, a4, b4, c4, d4, u41, u42, e4⟩⟩ := hbun
    let adj := symEdge c u₀ v₀
    let ps := (canonPathList n hn u₀ v₀).map π
    let m1 := (if u₀ < v₀ then canonPairMark1List n hn (pairIdx u₀ v₀)
      else canonPairMark2List n hn (pairIdx u₀ v₀)).map π
    let m2 := (if u₀ < v₀ then canonPairMark2List n hn (pairIdx u₀ v₀)
      else canonPairMark1List n hn (pairIdx u₀ v₀)).map π
    let m3 := (if u₀ < v₀ then canonPairMark3List n hn (pairIdx u₀ v₀)
      else canonPairMark4List n hn (pairIdx u₀ v₀)).map π
    let m4 := (if u₀ < v₀ then canonPairMark4List n hn (pairIdx u₀ v₀)
      else canonPairMark3List n hn (pairIdx u₀ v₀)).map π
    let code := Nat.pair
      (Nat.pair (Nat.pair a b) (Nat.pair (if adj then 1 else 0) (Encodable.encode ps)))
      (Nat.pair
        (Nat.pair (Nat.pair (Encodable.encode m1) (Nat.pair u11 u12))
          (Nat.pair (Encodable.encode m2) (Nat.pair u21 u22)))
        (Nat.pair (Nat.pair (Encodable.encode m3) (Nat.pair u31 u32))
          (Nat.pair (Encodable.encode m4) (Nat.pair u41 u42))))
    refine ⟨code, ?_⟩
    have hlt_u : 2 * pairU p + 1 < bundleBound (p, code) := by
      have := pairU_lt_pairV p; dsimp [bundleBound]; omega
    have hlt_v : 2 * pairV p + 1 < bundleBound (p, code) := by dsimp [bundleBound]; omega
    have hle_e : 2 * pairAdjBound (bundleAllVerts code) ≤ bundleBound (p, code) := by
      dsimp [bundleBound]; omega
    have hps_len : ps.length = n := hpw.1
    have hget_mem : ∀ k, k < n → ps.getD k 0 ∈ bundleAllVerts code := fun k hk => by
      dsimp only [bundleAllVerts, code]; simp only [Nat.unpair_pair, Denumerable.ofNat_encode,
        List.mem_append, List.mem_cons]
      left; left; left; left; right; right
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    have hadj_dec : decide ((if adj then 1 else 0) % 2 = 1) = adj := by cases adj <;> rfl
    dsimp only [bundleCheckU, bundleCheck]
    rw [evenSub_map_join2 _ _ _ _ hle_e, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · dsimp only [bundleCheckA]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt_u),
        List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt_v),
        List.getElem_range, List.getElem_range]
      simp only [Option.map_some, Option.getD_some, join2_odd, ofAtomicDiag_atomicDiag,
        code, Nat.unpair_pair, Denumerable.ofNat_encode, decide_true, Bool.true_and, a, b, d]
      have hbd : pairAdjBound (a :: b :: ps) ≤ pairAdjBound (bundleAllVerts code) :=
        pairAdjBound_mono fun x hx => by
          dsimp only [bundleAllVerts, code]; simp only [Nat.unpair_pair, Denumerable.ofNat_encode,
            List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with rfl | rfl | hx
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hx)))))
      exact (pathCheck_eq_true_iff hd hn hbd).mpr hpw
    · dsimp only [bundleCheckB, bundleMarkCheck]
      simp only [code, Nat.unpair_pair, Denumerable.ofNat_encode, hadj_dec, Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have hbd : pairAdjBound ((if adj = true then ps.getD 0 0 else ps.getD 1 0) ::
            u11 :: u12 :: m1) ≤ pairAdjBound (bundleAllVerts code) :=
          pairAdjBound_mono fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hx
            · split_ifs <;> exact hget_mem _ (by omega)
            · exact mem_bundleAllVerts_g1 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_self)
            · exact mem_bundleAllVerts_g1 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_of_mem _ List.mem_cons_self)
            · exact mem_bundleAllVerts_g1 code _ (by
                dsimp only [bundleVertsG, code]
                simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        exact (markerCheck_eq_true_iff hd (by omega) hbd).mpr ⟨l1, n1, a1, b1, c1, d1, e1⟩
      · have hbd : pairAdjBound ((if adj = true then ps.getD (n - 1) 0 else ps.getD (n - 2) 0) ::
            u21 :: u22 :: m2) ≤ pairAdjBound (bundleAllVerts code) :=
          pairAdjBound_mono fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hx
            · split_ifs <;> exact hget_mem _ (by omega)
            · exact mem_bundleAllVerts_g2 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_self)
            · exact mem_bundleAllVerts_g2 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_of_mem _ List.mem_cons_self)
            · exact mem_bundleAllVerts_g2 code _ (by
                dsimp only [bundleVertsG, code]
                simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        exact (markerCheck_eq_true_iff hd (by omega) hbd).mpr ⟨l2, n2, a2, b2, c2, d2, e2⟩
      · have hbd : pairAdjBound ((if adj = true then ps.getD 1 0 else ps.getD 0 0) ::
            u31 :: u32 :: m3) ≤ pairAdjBound (bundleAllVerts code) :=
          pairAdjBound_mono fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hx
            · split_ifs <;> exact hget_mem _ (by omega)
            · exact mem_bundleAllVerts_g3 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_self)
            · exact mem_bundleAllVerts_g3 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_of_mem _ List.mem_cons_self)
            · exact mem_bundleAllVerts_g3 code _ (by
                dsimp only [bundleVertsG, code]
                simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        exact (markerCheck_eq_true_iff hd (by omega) hbd).mpr ⟨l3, n3, a3, b3, c3, d3, e3⟩
      · have hbd : pairAdjBound ((if adj = true then ps.getD (n - 2) 0 else ps.getD (n - 1) 0) ::
            u41 :: u42 :: m4) ≤ pairAdjBound (bundleAllVerts code) :=
          pairAdjBound_mono fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hx
            · split_ifs <;> exact hget_mem _ (by omega)
            · exact mem_bundleAllVerts_g4 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_self)
            · exact mem_bundleAllVerts_g4 code _ (by
                dsimp only [bundleVertsG, code]; simp only [Nat.unpair_pair]
                exact List.mem_cons_of_mem _ List.mem_cons_self)
            · exact mem_bundleAllVerts_g4 code _ (by
                dsimp only [bundleVertsG, code]
                simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        exact (markerCheck_eq_true_iff hd (by omega) hbd).mpr ⟨l4, n4, a4, b4, c4, d4, e4⟩
  have hfind := IsTuringOpOn.of_prefix_rfind hB hP htot
  have hextract : Computable bundleExtract := primrec_bundleExtract.to_comp
  refine ((hfind.postcomp_computable hextract).comp hjoin (Set.mapsTo_image _ _)).congr
    fun O hO p => ?_
  have hQ : join2 O (fun w => Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) w) ∈ S2 :=
    ⟨O, hO, rfl⟩
  have hex := htot _ hQ p
  dsimp only [Function.comp_apply, id_eq]
  simp only [hex, ↓reduceDIte]
  have hbun1 := hP_sound O hO p _ (@Nat.find_spec _ (fun _ => Classical.dec _) hex)
  generalize @Nat.find _ (fun _ => Classical.dec _) hex = N at hbun1 ⊢
  obtain ⟨c, _, π, rfl⟩ := (mem_cfIsoDiagSet_iff n hn O).mp hO
  let d := π • cfGraphConfig n hn c
  rw [ofAtomicDiag_atomicDiag] at hbun1 ⊢
  have hinf : {u | isDesig d u}.Infinite := by
    simpa [d, ofAtomicDiag_atomicDiag] using infinite_isDesig_of_mem_cfIsoDiagSet hO
  have huniq : ∀ adj₁ ps₁ m1₁ m2₁ m3₁ m4₁ adj₂ ps₂ m1₂ m2₂ m3₂ m4₂,
      IsPairBundle n d (Nat.nth (isDesig d) (pairU p)) (Nat.nth (isDesig d) (pairV p))
        adj₁ ps₁ m1₁ m2₁ m3₁ m4₁ →
      IsPairBundle n d (Nat.nth (isDesig d) (pairU p)) (Nat.nth (isDesig d) (pairV p))
        adj₂ ps₂ m1₂ m2₂ m3₂ m4₂ →
      adj₁ = adj₂ ∧ ps₁ ++ m1₁ ++ m2₁ ++ m3₁ ++ m4₁ = ps₂ ++ m1₂ ++ m2₂ ++ m3₂ ++ m4₂ := by
    intro adj₁ ps₁ m1₁ m2₁ m3₁ m4₁ adj₂ ps₂ m1₂ m2₂ m3₂ m4₂ hb1 hb2
    let a := Nat.nth (isDesig d) (pairU p); let b := Nat.nth (isDesig d) (pairV p)
    have ha0 := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (π⁻¹ a)).mpr
      (by simpa [d, a] using Nat.nth_mem_of_infinite hinf (pairU p))
    have hb0 := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (π⁻¹ b)).mpr
      (by simpa [d, b] using Nat.nth_mem_of_infinite hinf (pairV p))
    rw [isDesig_cfGraphConfig_iff] at ha0 hb0
    let u₀ := (π⁻¹ a) / 3; let v₀ := (π⁻¹ b) / 3
    have hu0 : π (3 * u₀) = a := by
      have : 3 * u₀ = π⁻¹ a := by omega
      rw [this]; simp
    have hv0 : π (3 * v₀) = b := by
      have : 3 * v₀ = π⁻¹ b := by omega
      rw [this]; simp
    have huv0 : u₀ ≠ v₀ := by
      intro heq; have hab : a = b := by rw [← hu0, ← hv0, heq]
      have hlt := pairU_lt_pairV p
      have := (Nat.nth_strictMono hinf).injective hab; omega
    have h1 := isPairBundle_unique n hn c huv0 ((isPairBundle_of_perm_smul hn
      (c := cfGraphConfig n hn c) (f := π) rfl (3 * u₀) (3 * v₀) adj₁
      (ps₁.map (⇑π⁻¹)) (m1₁.map (⇑π⁻¹)) (m2₁.map (⇑π⁻¹)) (m3₁.map (⇑π⁻¹)) (m4₁.map (⇑π⁻¹))).mpr
      (by simpa [hu0, hv0, List.map_map] using hb1))
    have h2 := isPairBundle_unique n hn c huv0 ((isPairBundle_of_perm_smul hn
      (c := cfGraphConfig n hn c) (f := π) rfl (3 * u₀) (3 * v₀) adj₂
      (ps₂.map (⇑π⁻¹)) (m1₂.map (⇑π⁻¹)) (m2₂.map (⇑π⁻¹)) (m3₂.map (⇑π⁻¹)) (m4₂.map (⇑π⁻¹))).mpr
      (by simpa [hu0, hv0, List.map_map] using hb2))
    refine ⟨h1.1.trans h2.1.symm, ?_⟩
    have hcat := congrArg (List.map π) (h1.2.trans h2.2.symm)
    simpa [List.map_append, List.map_map] using hcat
  have hex_b : ∃ adj ps m1 m2 m3 m4,
      IsPairBundle n d (Nat.nth (isDesig d) (pairU p)) (Nat.nth (isDesig d) (pairV p))
        adj ps m1 m2 m3 m4 := ⟨_, _, _, _, _, _, hbun1⟩
  dsimp only [uniquePairBundle, bundleExtract]
  rw [dite_eq_left hex_b]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex_b)))))
  obtain ⟨ha, hl⟩ := huniq _ _ _ _ _ _ _ _ _ _ _ _ hbun1 hspec
  congr 1
  · rw [← ha]; by_cases h : N.unpair.1.unpair.2.unpair.1 % 2 = 1 <;> simp [h]
  · exact congrArg Encodable.encode hl

end CycleFreeBundleOps

end Papers.arxiv_2512_09832
