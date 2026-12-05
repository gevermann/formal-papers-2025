module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07496.Defs
public import Papers.arxiv_2502_07496.PathLowerBounds
public import Papers.arxiv_2502_07496.LayerGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Part 3): General Diameter-`d` Lower Bound (Theorem 4)

This module completes Section 4.1 of Duncan Adamson, *Exploring Word-Representable Temporal Graphs*
(`arXiv:2502.07496`) by proving **Theorem 4**:

## Main results
- `ultimate_lower_bound`: for every pair of natural numbers `1 ≤ d < n`, there exists a word
  `w : List (Fin n)` representing a connected graph `wordGraph w` of exact diameter `d` such that
  `wordTemporalGraph w` is explorable from every starting vertex and every exploring temporal walk
  `W` requires `d * n ≤ 24 * W.duration` timesteps (i.e. $\Omega(d n)$).
-/

public section

namespace Papers.arxiv_2502_07496

/-! ### 3. General Diameter-`d` Layer Construction and Theorem 4 -/

section UltimateLowerBound

private def layerSizes (n d : ℕ) : Fin (d + 1) → ℕ :=
  fun j ↦ if j.val = 0 then n - d else 1

private lemma heq_fin_of_val_eq {L : ℕ} {sizes : Fin L → ℕ} {j₁ j₂ : Fin L}
    (hj : j₁ = j₂) {a : Fin (sizes j₁)} {b : Fin (sizes j₂)} (hv : a.val = b.val) :
    HEq a b := by
  subst hj
  exact heq_of_eq (Fin.ext hv)

private def layerEquiv {n d : ℕ} (hdn : d < n) :
    LayerVertex (d + 1) (layerSizes n d) ≃ Fin n where
  toFun v :=
    if h0 : v.1.val = 0 then
      ⟨v.2.val, by have := v.2.isLt; simp only [layerSizes, h0, ↓reduceIte] at this; omega⟩
    else
      ⟨n - d - 1 + v.1.val, by have := v.1.isLt; omega⟩
  invFun x :=
    if hx : x.val < n - d then
      ⟨⟨0, Nat.zero_lt_succ d⟩, ⟨x.val, by simp [layerSizes]; omega⟩⟩
    else
      ⟨⟨x.val - (n - d) + 1, by omega⟩, ⟨0, by simp [layerSizes]⟩⟩
  left_inv v := by
    rcases v with ⟨j, i⟩
    dsimp only
    set x : Fin n :=
      if h0 : j.val = 0 then
        ⟨i.val, by have := i.isLt; simp only [layerSizes, h0, ↓reduceIte] at this; omega⟩
      else
        ⟨n - d - 1 + j.val, by have := j.isLt; omega⟩
    by_cases h0 : j.val = 0
    · have hi := i.isLt
      simp only [layerSizes, h0, ↓reduceIte] at hi
      have hx : x = ⟨i.val, by omega⟩ := by simp [x, h0]
      rw [hx]
      simp only [hi, ↓reduceDIte]
      have hj0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = j := Fin.ext h0.symm
      exact Sigma.ext hj0 (heq_fin_of_val_eq (sizes := layerSizes n d) hj0 rfl)
    · have hj_lt := j.isLt
      have hx : x = ⟨n - d - 1 + j.val, by omega⟩ := by simp [x, h0]
      rw [hx]
      have hge : ¬ n - d - 1 + j.val < n - d := by omega
      simp only [hge, ↓reduceDIte]
      have hj_eq : (⟨n - d - 1 + j.val - (n - d) + 1, by omega⟩ : Fin (d + 1)) = j :=
        Fin.ext (by dsimp only; omega)
      have hi0 : i.val = 0 := by
        have hi := i.isLt
        simp only [layerSizes, h0, ↓reduceIte] at hi
        omega
      exact Sigma.ext hj_eq
        (heq_fin_of_val_eq (sizes := layerSizes n d) hj_eq (by change 0 = i.val; omega))
  right_inv x := by
    dsimp only
    set v : LayerVertex (d + 1) (layerSizes n d) :=
      if hx : x.val < n - d then
        ⟨⟨0, Nat.zero_lt_succ d⟩, ⟨x.val, by simp [layerSizes]; omega⟩⟩
      else
        ⟨⟨x.val - (n - d) + 1, by omega⟩, ⟨0, by simp [layerSizes]⟩⟩
    by_cases hx : x.val < n - d
    · have hv : v = ⟨⟨0, Nat.zero_lt_succ d⟩, ⟨x.val, by simp [layerSizes]; omega⟩⟩ := by
        simp [v, hx]
      rw [hv]
      exact Fin.ext rfl
    · have hv : v = ⟨⟨x.val - (n - d) + 1, by omega⟩, ⟨0, by simp [layerSizes]⟩⟩ := by
        simp [v, hx]
      rw [hv]
      have hne : x.val - (n - d) + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

private lemma wordGraph_map_equiv {α β : Type*} (e : α ≃ β) (w : List α) (x y : β) :
    (wordGraph (w.map e)).Adj x y ↔ (wordGraph w).Adj (e.symm x) (e.symm y) := by
  rw [wordGraph_adj_iff, wordGraph_adj_iff, SimpleGraph.alternatesIn_def,
    SimpleGraph.alternatesIn_def]
  have hne : x ≠ y ↔ e.symm x ≠ e.symm y := by
    constructor
    · intro h heq; exact h (e.symm.injective heq)
    · intro h heq; exact h (congrArg e.symm heq)
  have hmem : ∀ z : β, z ∈ w.map e ↔ e.symm z ∈ w := by
    intro z
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      simpa using ha
    · intro h
      simpa using List.mem_map_of_mem (f := e) h
  have hget : ∀ (i : ℕ) (hi : i < w.length) (z : β),
      ((w.map e)[i]'(by simp [hi]) = z ↔ w[i]'hi = e.symm z) := by
    intro i hi z
    rw [List.getElem_map]
    exact e.eq_symm_apply.symm
  constructor
  · rintro ⟨hxy, hx, hy, h1, h2⟩
    refine ⟨hne.mp hxy, (hmem x).mp hx, (hmem y).mp hy,
      fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
    · obtain ⟨k, hk, hik, hkj, hwk⟩ := h1 i j (by simp [hi]) (by simp [hj]) hij
        ((hget i hi x).mpr hwi) ((hget j hj x).mpr hwj)
      have hk' : k < w.length := by simpa using hk
      exact ⟨k, hk', hik, hkj, (hget k hk' y).mp hwk⟩
    · obtain ⟨k, hk, hik, hkj, hwk⟩ := h2 i j (by simp [hi]) (by simp [hj]) hij
        ((hget i hi y).mpr hwi) ((hget j hj y).mpr hwj)
      have hk' : k < w.length := by simpa using hk
      exact ⟨k, hk', hik, hkj, (hget k hk' x).mp hwk⟩
  · rintro ⟨hxy, hx, hy, h1, h2⟩
    refine ⟨hne.mpr hxy, (hmem x).mpr hx, (hmem y).mpr hy,
      fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
    · have hi' : i < w.length := by simpa using hi
      have hj' : j < w.length := by simpa using hj
      obtain ⟨k, hk, hik, hkj, hwk⟩ := h1 i j hi' hj' hij
        ((hget i hi' x).mp hwi) ((hget j hj' x).mp hwj)
      exact ⟨k, by simp [hk], hik, hkj, (hget k hk y).mpr hwk⟩
    · have hi' : i < w.length := by simpa using hi
      have hj' : j < w.length := by simpa using hj
      obtain ⟨k, hk, hik, hkj, hwk⟩ := h2 i j hi' hj' hij
        ((hget i hi' y).mp hwi) ((hget j hj' y).mp hwj)
      exact ⟨k, by simp [hk], hik, hkj, (hget k hk x).mpr hwk⟩

private lemma timestepFactors_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : List α) :
    timestepFactors (w.map e) = (timestepFactors w).map (List.map e) := by
  symm
  refine timestepFactors_eq_of_partition ?_ ?_ ?_
  · rw [← List.map_flatten, flatten_timestepFactors]
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact ⟨by simp [mem_timestepFactors_ne_nil hg],
      (mem_timestepFactors_nodup hg).map e.injective⟩
  · intro i hi
    have hi' : i + 1 < (timestepFactors w).length := by simpa using hi
    have hne : (timestepFactors w)[i + 1]'hi' ≠ [] :=
      mem_timestepFactors_ne_nil (List.getElem_mem hi')
    have hmem : ((timestepFactors w)[i + 1]'hi').head hne ∈
        (timestepFactors w)[i]'(Nat.lt_of_succ_lt hi') :=
      head_mem_prev_of_timestepFactors w i hi'
    have hget1 : ((timestepFactors w).map (List.map e))[i + 1]'hi =
        ((timestepFactors w)[i + 1]'hi').map e := by simp
    have hget0 : ((timestepFactors w).map (List.map e))[i]'(Nat.lt_of_succ_lt hi) =
        ((timestepFactors w)[i]'(Nat.lt_of_succ_lt hi')).map e := by simp
    refine ⟨by rw [hget1]; simp [hne], ?_⟩
    have hhead : (((timestepFactors w).map (List.map e))[i + 1]'hi).head
        (by rw [hget1]; simp [hne]) = e (((timestepFactors w)[i + 1]'hi').head hne) := by
      have : ∀ (l₁ l₂ : List β) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
          l₁ = l₂ → l₁.head h₁ = l₂.head h₂ := fun _ _ _ _ h ↦ by subst h; rfl
      rw [this _ (((timestepFactors w)[i + 1]'hi').map e) _ (by simp [hne]) hget1, List.head_map]
    rw [hhead, hget0]
    exact List.mem_map_of_mem hmem

private def layerZeroList (n d : ℕ) :
    List (LayerVertex (d + 1) (layerSizes n d)) :=
  (List.finRange (n - d)).map fun i ↦
    ⟨⟨0, Nat.zero_lt_succ d⟩, ⟨i.val, by simp [layerSizes]⟩⟩

private def singleLayerVert {n d : ℕ} (j : Fin (d + 1)) (hj : j.val ≠ 0) :
    LayerVertex (d + 1) (layerSizes n d) :=
  ⟨j, ⟨0, by simp [layerSizes, hj]⟩⟩

private lemma eq_singleLayerVert_of_ne_zero {n d : ℕ}
    (v : LayerVertex (d + 1) (layerSizes n d)) (hv : v.1.val ≠ 0) :
    v = singleLayerVert v.1 hv := by
  rcases v with ⟨j, i⟩
  dsimp only at hv
  have hi := i.isLt
  simp only [layerSizes, hv, ↓reduceIte] at hi
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [singleLayerVert]; omega)))

private def expandAlt (n d : ℕ) :
    Bool → List (Fin (d + 1)) → List (LayerVertex (d + 1) (layerSizes n d))
  | _, [] => []
  | rev, j :: rest =>
    if h : j.val = 0 then
      (if rev then (layerZeroList n d).reverse else layerZeroList n d) ++
        expandAlt n d (!rev) rest
    else
      singleLayerVert j h :: expandAlt n d rev rest

private lemma expandAlt_append {n d : ℕ} (rev : Bool)
    (l₁ l₂ : List (Fin (d + 1))) :
    expandAlt n d rev (l₁ ++ l₂) =
      expandAlt n d rev l₁ ++
        expandAlt n d (xor rev (decide (l₁.count 0 % 2 = 1))) l₂ := by
  induction l₁ generalizing rev with
  | nil => simp [expandAlt]
  | cons j js ih =>
    simp only [List.cons_append, expandAlt]
    by_cases h0 : j.val = 0
    · have hj0 : j = 0 := Fin.ext h0
      simp only [h0, ↓reduceDIte, List.append_assoc, ih (!rev)]
      have hcnt : (j :: js).count 0 = js.count 0 + 1 := by simp [hj0]
      rw [hcnt]
      have hb : ((!rev) ^^ decide (js.count 0 % 2 = 1)) =
          (rev ^^ decide ((js.count 0 + 1) % 2 = 1)) := by
        cases rev <;> by_cases hp : js.count 0 % 2 = 1
        · have h1 : (js.count 0 + 1) % 2 ≠ 1 := by omega
          simp [hp, h1]
        · have h1 : (js.count 0 + 1) % 2 = 1 := by omega
          simp [hp, h1]
        · have h1 : (js.count 0 + 1) % 2 ≠ 1 := by omega
          simp [hp, h1]
        · have h1 : (js.count 0 + 1) % 2 = 1 := by omega
          simp [hp, h1]
      rw [hb]
    · have hjne : j ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
      simp only [h0, ↓reduceDIte, List.cons_append, ih rev]
      have hcnt : (j :: js).count 0 = js.count 0 := by simp [hjne]
      rw [hcnt]

private lemma mem_expandAlt_fst {n d : ℕ} {rev : Bool}
    {f : List (Fin (d + 1))} {v : LayerVertex (d + 1) (layerSizes n d)}
    (hv : v ∈ expandAlt n d rev f) : v.1 ∈ f := by
  induction f generalizing rev with
  | nil => simp [expandAlt] at hv
  | cons j js ih =>
    simp only [expandAlt] at hv
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, List.mem_append] at hv
      rcases hv with hmem | hrest
      · have hj0 : j = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext h0
        have hv1 : v.1 = ⟨0, Nat.zero_lt_succ d⟩ := by
          split_ifs at hmem
          · rw [List.mem_reverse] at hmem
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem; rfl
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem; rfl
        rw [hv1, ← hj0]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem j (ih hrest)
    · simp only [h0, ↓reduceDIte, List.mem_cons] at hv
      rcases hv with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem j (ih hrest)

private lemma mem_expandAlt_of_fst_mem {n d : ℕ} {rev : Bool}
    {f : List (Fin (d + 1))} {v : LayerVertex (d + 1) (layerSizes n d)}
    (hv : v.1 ∈ f) : v ∈ expandAlt n d rev f := by
  induction f generalizing rev with
  | nil => simp at hv
  | cons j js ih =>
    simp only [expandAlt]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, List.mem_append]
      rcases List.mem_cons.mp hv with hveq | hrest
      · left
        have hv_in : v ∈ layerZeroList n d := by
          rcases v with ⟨jv, iv⟩
          dsimp only at hveq
          have hjv : jv = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext (by rw [hveq]; exact h0)
          have hi : iv.val < n - d := by
            have := iv.isLt
            have hv0 : jv.val = 0 := by rw [hveq]; exact h0
            simp only [layerSizes, hv0, ↓reduceIte] at this
            exact this
          refine List.mem_map.mpr ⟨⟨iv.val, hi⟩, List.mem_finRange _, ?_⟩
          exact Sigma.ext hjv.symm (heq_fin_of_val_eq hjv.symm rfl)
        split_ifs
        · exact List.mem_reverse.mpr hv_in
        · exact hv_in
      · exact Or.inr (ih hrest)
    · simp only [h0, ↓reduceDIte, List.mem_cons]
      rcases List.mem_cons.mp hv with hveq | hrest
      · left
        have hv0 : v.1.val ≠ 0 := by rw [hveq]; exact h0
        have heq := eq_singleLayerVert_of_ne_zero v hv0
        rw [heq]
        exact Sigma.ext hveq (heq_fin_of_val_eq hveq rfl)
      · exact Or.inr (ih hrest)

private lemma expandAlt_ne_nil {n d : ℕ} (hdn : d < n) (rev : Bool)
    {f : List (Fin (d + 1))} (hf : f ≠ []) : expandAlt n d rev f ≠ [] := by
  cases f with
  | nil => exact absurd rfl hf
  | cons j js =>
    simp only [expandAlt]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
      intro hemp
      have hlen := congrArg List.length hemp
      simp only [List.length_append, List.length_nil] at hlen
      have hzl : (layerZeroList n d).length = n - d := by simp [layerZeroList]
      split_ifs at hlen <;> simp [hzl] at hlen <;> omega
    · simp [h0]

private lemma head_expandAlt_fst {n d : ℕ} (hdn : d < n) (rev : Bool)
    (l : List (Fin (d + 1))) (hl : l ≠ []) :
    ((expandAlt n d rev l).head (expandAlt_ne_nil hdn rev hl)).1 = l.head hl := by
  have hhead_eq : ∀ (l₁ l₂ : List (LayerVertex (d + 1) (layerSizes n d)))
      (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ → l₁.head h₁ = l₂.head h₂ :=
    fun _ _ _ _ h ↦ by subst h; rfl
  cases l with
  | nil => exact absurd rfl hl
  | cons j js =>
    simp only [List.head_cons]
    by_cases h0 : j.val = 0
    · have hzl_ne : (if rev then (layerZeroList n d).reverse
          else layerZeroList n d) ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        have hzl : (layerZeroList n d).length = n - d := by simp [layerZeroList]
        split_ifs at hlen <;> simp [hzl] at hlen <;> omega
      have heq_l : expandAlt n d rev (j :: js) =
          (if rev then (layerZeroList n d).reverse else layerZeroList n d) ++
            expandAlt n d (!rev) js := by
        simp [expandAlt, h0]
      have hmem_h : (expandAlt n d rev (j :: js)).head (expandAlt_ne_nil hdn rev hl) ∈
          if rev then (layerZeroList n d).reverse else layerZeroList n d := by
        rw [hhead_eq _ _ (expandAlt_ne_nil hdn rev hl)
          (List.append_ne_nil_of_left_ne_nil hzl_ne _) heq_l,
          List.head_append_of_ne_nil hzl_ne]
        exact List.head_mem hzl_ne
      have hj0 : j = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext h0
      refine Eq.trans ?_ hj0.symm
      split_ifs at hmem_h
      · rw [List.mem_reverse] at hmem_h
        obtain ⟨idx, _, hidx⟩ := List.mem_map.mp hmem_h; rw [← hidx]
      · obtain ⟨idx, _, hidx⟩ := List.mem_map.mp hmem_h; rw [← hidx]
    · have heq_l : expandAlt n d rev (j :: js) =
          singleLayerVert j h0 :: expandAlt n d rev js := by
        simp [expandAlt, h0]
      rw [hhead_eq _ _ (expandAlt_ne_nil hdn rev hl) (List.cons_ne_nil _ _) heq_l,
        List.head_cons]
      rfl

private lemma expandAlt_nodup {n d : ℕ} (rev : Bool)
    {f : List (Fin (d + 1))} (hnd : f.Nodup) : (expandAlt n d rev f).Nodup := by
  induction f generalizing rev with
  | nil => simp [expandAlt]
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    simp only [expandAlt]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]
      have hzl_nd : (layerZeroList n d).Nodup :=
        (List.nodup_finRange (n - d)).map fun a b hab ↦ by
          have h2 := eq_of_heq (Sigma.mk.inj hab).2
          exact Fin.ext (congrArg Fin.val h2)
      rw [List.nodup_append]
      refine ⟨by split_ifs <;> simp [hzl_nd], ih (!rev) hnd.2, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have ha1 : a.1 = j := by
        have hj0 : j = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext h0
        rw [hj0]
        split_ifs at ha
        · rw [List.mem_reverse] at ha; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; rfl
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; rfl
      have hb1 : a.1 ∈ js := mem_expandAlt_fst hb
      exact hnd.1 (ha1 ▸ hb1)
    · simp only [h0, ↓reduceDIte, List.nodup_cons]
      refine ⟨fun hmem ↦ hnd.1 (mem_expandAlt_fst hmem), ih rev hnd.2⟩

private lemma expandAlt_pathWord {n d : ℕ} (hd : 2 ≤ d) :
    expandAlt n d false (pathWord (d + 1)) =
      repairedLayerWord (by omega) (layerSizes n d) := by
  have hpref : ∀ m ≤ 2 * (d + 1),
      expandAlt n d false
        ((List.finRange m).map fun p ↦ pathLetter (n := d + 1) (by omega) p.val) =
      ((List.finRange m).map fun p ↦
        layerBlock (L := d + 1) (by omega) (layerSizes n d) p.val).flatten := by
    intro m hm
    induction m with
    | zero => simp [expandAlt]
    | succ m ih =>
      have hfr : List.finRange (m + 1) =
          (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_finRange] at h1
          simp only [List.getElem_finRange]
          by_cases hlt : idx < m
          · rw [List.getElem_append_left (by simp [hlt])]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hsub0 : idx - ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).length = 0 := by
              simp; omega
            simp only [hsub0, List.getElem_singleton]
            exact Fin.ext (by simp only [Fin.val_cast]; omega)
      rw [hfr, List.map_append, List.map_append, List.flatten_append, List.map_map, List.map_map,
        expandAlt_append]
      have hleft1 :
          ((List.finRange m).map
            ((fun p : Fin (m + 1) ↦ pathLetter (n := d + 1) (by omega) p.val) ∘
              Fin.castLE (Nat.le_succ m))) =
          (List.finRange m).map fun p : Fin m ↦ pathLetter (n := d + 1) (by omega) p.val := rfl
      have hleft2 :
          ((List.finRange m).map
            ((fun p : Fin (m + 1) ↦ layerBlock (L := d + 1) (by omega) (layerSizes n d) p.val) ∘
              Fin.castLE (Nat.le_succ m))) =
          (List.finRange m).map fun p : Fin m ↦
            layerBlock (L := d + 1) (by omega) (layerSizes n d) p.val := rfl
      rw [hleft1, hleft2, ih (by omega)]
      congr 1
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hcnt0 :
          ((List.finRange m).map fun p ↦ pathLetter (n := d + 1) (by omega) p.val).count 0 =
          if m = 0 then 0 else if m ≤ 2 then 1 else 2 := by
        clear ih hfr hleft1 hleft2
        induction m with
        | zero => simp
        | succ m' ihm =>
          have hfr' : List.finRange (m' + 1) =
              (List.finRange m').map (Fin.castLE (Nat.le_succ m')) ++
                [⟨m', Nat.lt_succ_self m'⟩] := by
            apply List.ext_getElem
            · simp
            · intro idx h1 h2
              simp only [List.length_finRange] at h1
              simp only [List.getElem_finRange]
              by_cases hlt : idx < m'
              · rw [List.getElem_append_left (by simp [hlt])]; simp
              · rw [List.getElem_append_right (by simp; omega)]
                have hsub0 : idx - ((List.finRange m').map
                    (Fin.castLE (Nat.le_succ m'))).length = 0 := by simp; omega
                simp only [hsub0, List.getElem_singleton]
                exact Fin.ext (by simp only [Fin.val_cast]; omega)
          rw [hfr', List.map_append, List.count_append, List.map_map]
          have hl : ((List.finRange m').map
              ((fun p : Fin (m' + 1) ↦ pathLetter (n := d + 1) (by omega) p.val) ∘
                Fin.castLE (Nat.le_succ m'))) =
              (List.finRange m').map fun p : Fin m' ↦ pathLetter (n := d + 1) (by omega) p.val :=
            rfl
          rw [hl, ihm (by omega)]
          simp only [List.map_cons, List.map_nil, List.count_singleton]
          have hpl0 : pathLetter (n := d + 1) (by omega) m' = 0 ↔ m' = 0 ∨ m' = 2 := by
            have h0eq : (0 : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ := rfl
            rw [h0eq, pathLetter_eq_iff (n := d + 1) (by omega) (by omega) ⟨0, Nat.zero_lt_succ d⟩,
              pathFirstPos_zero (by omega), pathSecondPos_zero (by omega)]
          by_cases heq0 : pathLetter (n := d + 1) (by omega) m' = 0
          · have hm'_cases : m' = 0 ∨ m' = 2 := hpl0.mp heq0
            simp only [heq0, beq_self_eq_true, ↓reduceIte]
            rcases hm'_cases with rfl | rfl <;> simp
          · have hm'_ne : m' ≠ 0 ∧ m' ≠ 2 := by
              constructor <;> intro h <;> exact heq0 (hpl0.mpr (by omega))
            simp [heq0]
            split_ifs <;> omega
      rw [hcnt0]
      unfold expandAlt
      by_cases hm0 : m = 0
      · subst hm0
        have hpl : pathLetter (n := d + 1) (by omega) 0 = ⟨0, Nat.zero_lt_succ d⟩ :=
          (pathLetter_eq_iff (n := d + 1) (by omega) (by omega) _).mpr
            (Or.inl (pathFirstPos_zero (n := d + 1) (by omega)).symm)
        rw [layerBlock_eq_of_pathLetter (by omega) (layerSizes n d) hpl,
          pathFirstPos_zero (n := d + 1) (by omega)]
        simp only [↓reduceIte, hpl, ↓reduceDIte, expandAlt, List.append_nil]
        rfl
      · by_cases hm2 : m = 2
        · subst hm2
          have hpl : pathLetter (n := d + 1) (by omega) 2 = ⟨0, Nat.zero_lt_succ d⟩ :=
            (pathLetter_eq_iff (n := d + 1) (by omega) (by omega) _).mpr
              (Or.inr (pathSecondPos_zero (by omega)).symm)
          rw [layerBlock_eq_of_pathLetter (by omega) (layerSizes n d) hpl,
            pathFirstPos_zero (n := d + 1) (by omega)]
          simp only [hm0, show (2 : ℕ) ≤ 2 by omega, ↓reduceIte, hpl, ↓reduceDIte,
            expandAlt, List.append_nil]
          rfl
        · have hne0 : (pathLetter (n := d + 1) (by omega) m).val ≠ 0 := by
            intro hval
            have heq : pathLetter (n := d + 1) (by omega) m = ⟨0, Nat.zero_lt_succ d⟩ :=
              Fin.ext hval
            rw [pathLetter_eq_iff (n := d + 1) (by omega) (by omega),
              pathFirstPos_zero (n := d + 1) (by omega),
              pathSecondPos_zero (by omega)] at heq
            omega
          rw [layerBlock_eq_of_pathLetter (by omega) (layerSizes n d) rfl]
          simp only [hne0, ↓reduceDIte, expandAlt]
          have hsz : layerSizes n d (pathLetter (n := d + 1) (by omega) m) = 1 := by
            simp [layerSizes, hne0]
          have hasc :
              ((List.finRange (layerSizes n d (pathLetter (n := d + 1) (by omega) m))).map
                fun i ↦ (⟨pathLetter (n := d + 1) (by omega) m, i⟩ :
                  LayerVertex (d + 1) (layerSizes n d))) =
              [singleLayerVert (pathLetter (n := d + 1) (by omega) m) hne0] := by
            apply List.ext_getElem
            · simp [hsz]
            · intro idx h1 h2
              have hidx0 : idx = 0 := by simp [hsz] at h1; omega
              subst hidx0
              simp only [List.getElem_map, List.getElem_finRange, List.getElem_singleton]
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [singleLayerVert])))
          rw [hasc]
          split_ifs <;> rfl
  have hfull := hpref (2 * (d + 1)) le_rfl
  rw [pathWord_eq_map_pathLetter (by omega), repairedLayerWord_eq_flatten]
  exact hfull

private lemma expandAlt_wordPow_pathWord {n d k : ℕ} (hd : 2 ≤ d) :
    expandAlt n d false (wordPow (pathWord (d + 1)) k) =
      wordPow (repairedLayerWord (by omega) (layerSizes n d)) k := by
  induction k with
  | zero => simp [expandAlt]
  | succ k ih =>
    rw [wordPow_succ_left, wordPow_succ_left, expandAlt_append, count_pathWord (by omega),
      expandAlt_pathWord hd]
    simpa using ih

private lemma timestepFactors_repairedLayerWord_pow {n d k : ℕ} (hd : 2 ≤ d) (hdn : d < n)
    (hk : 1 ≤ k) :
    timestepFactors (wordPow (repairedLayerWord (by omega) (layerSizes n d)) k) =
      (List.finRange (k * ((d + 2) / 2) + 1)).map fun t ↦
        expandAlt n d (decide (t.val % ((d + 2) / 2) = 1))
          (pathFactor (n := d + 1) (by omega) k t.val) := by
  symm
  let p := (d + 2) / 2
  have hp2 : 2 ≤ p := by omega
  have hp_eq : (d + 1 + 1) / 2 = p := by omega
  let pf : ℕ → List (Fin (d + 1)) := pathFactor (n := d + 1) (by omega) k
  let lf : ℕ → List (LayerVertex (d + 1) (layerSizes n d)) :=
    fun t ↦ expandAlt n d (decide (t % p = 1)) (pf t)
  have hcnt_pf : ∀ t,
      (pf t).count 0 =
        if t = k * p then 0
        else if t % p = 0 ∨ t % p = 1 then 1 else 0 := by
    intro t
    have h0 : (0 : Fin (d + 1)) = ⟨0, by omega⟩ := rfl
    rw [h0]
    have h := count_pathFactor_zero (n := d + 1) (k := k) (t := t) (by omega) hk
    simpa only [pf, hp_eq] using h
  refine timestepFactors_eq_of_partition ?_ ?_ ?_
  · have hpart :
        ((List.finRange (k * p + 1)).map fun t ↦ pf t.val).flatten =
        wordPow (pathWord (d + 1)) k := by
      have h := timestepFactors_pathWord_pow (n := d + 1) (k := k) (by omega) hk
      have hflat := flatten_timestepFactors (wordPow (pathWord (d + 1)) k)
      rw [h] at hflat
      simpa [pf, hp_eq] using hflat
    rw [← expandAlt_wordPow_pathWord hd, ← hpart]
    have haux : ∀ m ≤ k * p + 1,
        expandAlt n d false (((List.finRange m).map fun t ↦ pf t.val).flatten) =
          ((List.finRange m).map fun t ↦ lf t.val).flatten ∧
        (m ≤ k * p →
          (((List.finRange m).map fun t ↦ pf t.val).flatten.count 0 % 2 = 1 ↔
            m % p = 1)) := by
      intro m hm
      induction m with
      | zero => simp [expandAlt]
      | succ m ih =>
        have hfr : List.finRange (m + 1) =
            (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.length_finRange] at h1
            simp only [List.getElem_finRange]
            by_cases hlt : idx < m
            · rw [List.getElem_append_left (by simp [hlt])]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              have hsub0 : idx - ((List.finRange m).map
                  (Fin.castLE (Nat.le_succ m))).length = 0 := by simp; omega
              simp only [hsub0, List.getElem_singleton]
              exact Fin.ext (by simp only [Fin.val_cast]; omega)
        obtain ⟨ih_eq, ih_par⟩ := ih (by omega)
        have ih_par' := ih_par (by omega)
        rw [hfr, List.map_append, List.map_append, List.flatten_append, List.flatten_append,
          List.map_map, List.map_map]
        have hl1 : ((List.finRange m).map ((fun t : Fin (m + 1) ↦ pf t.val) ∘
            Fin.castLE (Nat.le_succ m))).flatten =
            ((List.finRange m).map fun t : Fin m ↦ pf t.val).flatten := rfl
        have hl2 : ((List.finRange m).map ((fun t : Fin (m + 1) ↦ lf t.val) ∘
            Fin.castLE (Nat.le_succ m))).flatten =
            ((List.finRange m).map fun t : Fin m ↦ lf t.val).flatten := rfl
        rw [hl1, hl2, expandAlt_append, ih_eq]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, Bool.false_xor]
        have hdec :
            decide (((List.finRange m).map fun t : Fin m ↦ pf t.val).flatten.count 0 % 2 = 1) =
            decide (m % p = 1) :=
          decide_eq_decide.mpr ih_par'
        refine ⟨by rw [hdec], fun hm1_le ↦ ?_⟩
        rw [List.count_append, hcnt_pf m]
        have hmkp : m ≠ k * p := by omega
        simp only [hmkp, ↓reduceIte]
        have hmod_succ : (m + 1) % p = if m % p + 1 = p then 0 else m % p + 1 := by
          have hdiv := (Nat.div_add_mod m p).symm
          have hlt := Nat.mod_lt m (show 0 < p by omega)
          by_cases hsp : m % p + 1 = p
          · simp only [hsp, ↓reduceIte]
            have : m + 1 = p * (m / p + 1) := by rw [Nat.mul_succ]; omega
            rw [this, Nat.mul_mod_right]
          · simp only [hsp, ↓reduceIte]
            have : m + 1 = p * (m / p) + (m % p + 1) := by omega
            rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        set c := ((List.finRange m).map fun t : Fin m ↦ pf t.val).flatten.count 0
        have hpar_eq : c % 2 = if m % p = 1 then 1 else 0 := by
          by_cases h1 : m % p = 1
          · simp only [h1, ↓reduceIte]; exact ih_par'.mpr h1
          · simp only [h1, ↓reduceIte]
            have hne1 : c % 2 ≠ 1 := fun hc ↦ h1 (ih_par'.mp hc)
            omega
        rw [hmod_succ]
        by_cases hs0 : m % p = 0
        · simp only [hs0, true_or, ↓reduceIte] at hpar_eq ⊢
          have hc1 : (c + 1) % 2 = 1 := by omega
          have h1p : (1 : ℕ) ≠ p := by omega
          simp only [hc1, h1p, ↓reduceIte]
        · by_cases hs1 : m % p = 1
          · simp only [hs1, or_true, ↓reduceIte] at hpar_eq ⊢
            have hc1 : (c + 1) % 2 = 0 := by omega
            simp only [hc1, Nat.zero_ne_one, false_iff]
            by_cases hsp : 1 + 1 = p
            · simp only [hsp, ↓reduceIte]; omega
            · simp only [hsp, ↓reduceIte]; omega
          · simp only [hs0, hs1, or_self, ↓reduceIte, Nat.add_zero] at hpar_eq ⊢
            simp only [hpar_eq, Nat.zero_ne_one, false_iff]
            by_cases hsp : m % p + 1 = p
            · simp only [hsp, ↓reduceIte]; omega
            · simp only [hsp, ↓reduceIte]; omega
    exact (haux (k * p + 1) le_rfl).1.symm
  · intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨expandAlt_ne_nil hdn _ (pathFactor_ne_nil (by omega) k t.val),
      expandAlt_nodup _ (pathFactor_nodup (by omega) k t.val)⟩
  · intro i hi
    have hi' : i + 1 < k * p + 1 := by
      simp only [List.length_map, List.length_finRange] at hi
      exact hi
    have hget1 : ((List.finRange (k * p + 1)).map fun t ↦ lf t.val)[i + 1]'hi = lf (i + 1) := by
      simp
    have hget0 : ((List.finRange (k * p + 1)).map fun t ↦ lf t.val)[i]'(Nat.lt_of_succ_lt hi) =
        lf i := by simp
    have hne1 : lf (i + 1) ≠ [] :=
      expandAlt_ne_nil hdn _ (pathFactor_ne_nil (by omega) k (i + 1))
    refine ⟨by rw [hget1]; exact hne1, ?_⟩
    have hhead_eq : ∀ (l₁ l₂ : List (LayerVertex (d + 1) (layerSizes n d)))
        (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ → l₁.head h₁ = l₂.head h₂ :=
      fun _ _ _ _ h ↦ by subst h; rfl
    rw [hhead_eq _ (lf (i + 1)) _ hne1 hget1, hget0]
    have hpf_greedy : (pf (i + 1)).head (pathFactor_ne_nil (by omega) k (i + 1)) ∈ pf i := by
      have hfac := timestepFactors_pathWord_pow (n := d + 1) (k := k) (by omega) hk
      have hhi : i + 1 < (timestepFactors (wordPow (pathWord (d + 1)) k)).length := by
        rw [hfac]; simp only [List.length_map, List.length_finRange, hp_eq]; exact hi'
      have hne : (timestepFactors (wordPow (pathWord (d + 1)) k))[i + 1]'hhi ≠ [] :=
        mem_timestepFactors_ne_nil (List.getElem_mem hhi)
      have hmem := head_mem_prev_of_timestepFactors (wordPow (pathWord (d + 1)) k) i hhi
      have h1 : (timestepFactors (wordPow (pathWord (d + 1)) k))[i + 1]'hhi = pf (i + 1) := by
        simp [hfac, pf]
      have h0 : (timestepFactors (wordPow (pathWord (d + 1)) k))[i]'(Nat.lt_of_succ_lt hhi) =
          pf i := by simp [hfac, pf]
      rw [h0] at hmem
      have hhd_eq : ((timestepFactors (wordPow (pathWord (d + 1)) k))[i + 1]'hhi).head hne =
          (pf (i + 1)).head (pathFactor_ne_nil (by omega) k (i + 1)) := by
        have : ∀ (a b : List (Fin (d + 1))) (ha : a ≠ []) (hb : b ≠ []),
            a = b → a.head ha = b.head hb := fun _ _ _ _ h ↦ by subst h; rfl
        exact this _ _ _ _ h1
      rwa [← hhd_eq]
    apply mem_expandAlt_of_fst_mem
    rw [head_expandAlt_fst hdn (decide ((i + 1) % p = 1)) (pf (i + 1))
      (pathFactor_ne_nil (by omega) k (i + 1))]
    exact hpf_greedy

private lemma complete_graph_case {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : List (Fin n),
      (wordGraph w).Represents w ∧
      (wordGraph w).Connected ∧
      (wordGraph w).diam = 1 ∧
      (∀ u : Fin n, (wordTemporalGraph w).Explorable u) ∧
      ∀ W : TemporalWalk (wordTemporalGraph w), W.Explores → 1 * n ≤ 24 * W.duration := by
  let base : List (Fin n) := List.finRange n
  let w : List (Fin n) := wordPow base n
  have hcount : ∀ x : Fin n, base.count x = 1 := fun x ↦
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange x)
  have hwg_base : wordGraph base = ⊤ := by
    ext x y
    rw [wordGraph_adj_iff, SimpleGraph.top_adj, SimpleGraph.alternatesIn_def]
    refine ⟨fun h ↦ h.1, fun hxy ↦ ⟨hxy, List.mem_finRange x, List.mem_finRange y, ?_, ?_⟩⟩
    · intro i j hi hj hij hwi hwj
      have : i = j := by
        have hi' : (base[i]'hi).val = i := by simp [base]
        have hj' : (base[j]'hj).val = j := by simp [base]
        rw [hwi] at hi'; rw [hwj] at hj'; omega
      omega
    · intro i j hi hj hij hwi hwj
      have : i = j := by
        have hi' : (base[i]'hi).val = i := by simp [base]
        have hj' : (base[j]'hj).val = j := by simp [base]
        rw [hwi] at hi'; rw [hwj] at hj'; omega
      omega
  have hwg : wordGraph w = ⊤ := by
    rw [wordGraph_wordPow_eq (by omega) (fun x y ↦ by rw [hcount, hcount]), hwg_base]
  have hrep : (wordGraph w).Represents w :=
    wordGraph_represents fun v ↦ (mem_wordPow_iff (by omega)).mpr (List.mem_finRange v)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (wordGraph w).Connected := by
    rw [hwg]
    exact SimpleGraph.connected_top
  have hdiam : (wordGraph w).diam = 1 := by
    rw [hwg]
    have hed_le : (⊤ : SimpleGraph (Fin n)).ediam ≤ 1 := by
      apply SimpleGraph.ediam_le_of_edist_le
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have hadj : (⊤ : SimpleGraph (Fin n)).Adj a b := hab
        exact (SimpleGraph.edist_le (.cons hadj .nil)).trans (by simp)
    have hge1 : (1 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin n)).edist ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      obtain ⟨p, hp⟩ := SimpleGraph.connected_top.exists_walk_length_eq_dist
        (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
      have hlen : 1 ≤ p.length := by
        cases p with
        | cons _ _ => simp
      have hed : (⊤ : SimpleGraph (Fin n)).edist ⟨0, by omega⟩ ⟨1, by omega⟩ =
          ((⊤ : SimpleGraph (Fin n)).dist ⟨0, by omega⟩ ⟨1, by omega⟩ : ℕ∞) :=
        (SimpleGraph.Reachable.coe_dist_eq_edist (SimpleGraph.connected_top _ _)).symm
      rw [hed, ← hp]; exact_mod_cast hlen
    have heq : (⊤ : SimpleGraph (Fin n)).ediam = 1 :=
      le_antisymm hed_le (hge1.trans SimpleGraph.edist_le_ediam)
    have hcast : ((⊤ : SimpleGraph (Fin n)).diam : ℕ∞) = 1 := by
      rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr (by rw [heq]; exact ENat.natCast_ne_top _), heq]
    exact Nat.cast_injective hcast
  have hfac : timestepFactors w = List.replicate n base := by
    symm
    refine timestepFactors_eq_of_partition ?_ ?_ ?_
    · have hrep_flat : ∀ m : ℕ, (List.replicate m base).flatten = wordPow base m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [List.replicate_succ, List.flatten_cons, ih, wordPow_succ_left]
      exact hrep_flat n
    · intro f hf
      rw [List.mem_replicate] at hf
      rw [hf.2]
      refine ⟨by intro hemp; have := congrArg List.length hemp; simp [base] at this; omega,
        List.nodup_finRange n⟩
    · intro i hi
      have h1 : (List.replicate n base)[i + 1]'hi = base := by simp
      have h0 : (List.replicate n base)[i]'(Nat.lt_of_succ_lt hi) = base := by simp
      have hne_b : base ≠ [] := by
        intro hemp; have := congrArg List.length hemp; simp [base] at this; omega
      refine ⟨by rw [h1]; exact hne_b, ?_⟩
      rw [h0]; exact List.mem_finRange _
  have hexp : ∀ u : Fin n, (wordTemporalGraph w).Explorable u := by
    intro u
    have hlife : (wordTemporalGraph w).lifetime = n := by
      rw [lifetime_wordTemporalGraph, hfac]; simp
    have hbuild : ∀ (m : ℕ) (hm : m ≤ n), ∃ (endv : Fin n)
        (p : (wordTemporalGraph w).underlyingGraph.Walk u endv),
        p.length ≤ m ∧ ∀ x : Fin n, x.val < m → x ∈ p.support := by
      intro m hm
      induction m with
      | zero => exact ⟨u, .nil, le_rfl, fun x hx ↦ by omega⟩
      | succ m ih =>
        obtain ⟨endv, p, hp_len, hp_sup⟩ := ih (by omega)
        let nxt : Fin n := ⟨m, by omega⟩
        by_cases heq : endv = nxt
        · refine ⟨endv, p, by omega, fun x hx ↦ ?_⟩
          by_cases hxm : x.val < m
          · exact hp_sup x hxm
          · have hxe : x = endv := by rw [heq]; exact Fin.ext (by dsimp [nxt]; omega)
            subst hxe; exact SimpleGraph.Walk.end_mem_support p
        · have hadj : (wordTemporalGraph w).underlyingGraph.Adj endv nxt := by
            rw [underlyingGraph_wordTemporalGraph, hwg, SimpleGraph.top_adj]; exact heq
          refine ⟨nxt, p.append (.cons hadj .nil), by simp; omega, fun x hx ↦ ?_⟩
          rw [SimpleGraph.Walk.mem_support_append_iff]
          by_cases hxm : x.val < m
          · exact Or.inl (hp_sup x hxm)
          · have hxe : x = nxt := Fin.ext (by dsimp [nxt]; omega)
            subst hxe; exact Or.inr (by simp)
    obtain ⟨endv, pFull, hp_len, hp_sup⟩ := hbuild n le_rfl
    obtain ⟨W, hstart, _, hvis, _⟩ :=
      TemporalWalk.ofStaticWalk_blocks pFull (P := 1) (fun q hq {a b} hab ↦ by
        have hlt : q < (wordTemporalGraph w).lifetime := by rw [hlife]; omega
        refine ⟨⟨q, hlt⟩, by change q * 1 ≤ q; omega, by change q < (q + 1) * 1; omega, ?_⟩
        rw [wordTemporalGraph_snapshot_adj_iff]
        refine ⟨(underlyingGraph_wordTemporalGraph w).symm ▸ hab, Or.inl ?_⟩
        have hget : (timestepFactors w)[q]'(by rw [← lifetime_wordTemporalGraph]; exact hlt) =
            base := by simp [hfac]
        rw [hget]; exact List.mem_finRange a)
    exact (TemporalGraph.explorable_iff _ _).mpr
      ⟨W, hstart, (TemporalWalk.explores_iff W).mpr fun v ↦ hvis v (hp_sup v v.isLt)⟩
  refine ⟨w, hrep, hconn, hdiam, hexp, fun W hW ↦ ?_⟩
  have hdur : n - 1 ≤ W.duration := by
    have := W.card_sub_one_le_duration hW
    simpa using this
  omega

/-- **Theorem 4**:
For every pair `n, d : ℕ` with `1 ≤ d` and `d < n`, there exists a word `w : List (Fin n)` such
that:
1. `(wordGraph w).Represents w` and `(wordGraph w).Connected`,
2. `(wordGraph w).diam = d`,
3. `wordTemporalGraph w` is explorable from every starting vertex `u : Fin n`, and
4. Every exploring temporal walk `W` on `wordTemporalGraph w` satisfies
   `d * n ≤ 24 * W.duration` (i.e. exploration requires $\Omega(d n)$ timesteps). -/
theorem ultimate_lower_bound {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    ∃ w : List (Fin n),
      (wordGraph w).Represents w ∧
      (wordGraph w).Connected ∧
      (wordGraph w).diam = d ∧
      (∀ u : Fin n, (wordTemporalGraph w).Explorable u) ∧
      ∀ W : TemporalWalk (wordTemporalGraph w), W.Explores → d * n ≤ 24 * W.duration := by
  by_cases hd1 : d = 1
  · subst hd1
    exact complete_graph_case (by omega)
  · have hd2 : 2 ≤ d := by omega
    let e := layerEquiv hdn
    let k : ℕ := 2 * n
    have hk1 : 1 ≤ k := by omega
    let w0 := wordPow (repairedLayerWord (by omega : 2 ≤ d + 1) (layerSizes n d)) k
    let w : List (Fin n) := w0.map e
    let layer : Fin n → ℕ := fun x ↦ (e.symm x).1.val
    have hadj_iff : ∀ x y : Fin n,
        (wordGraph w).Adj x y ↔ layer x + 1 = layer y ∨ layer y + 1 = layer x := by
      intro x y
      rw [wordGraph_map_equiv e w0 x y]
      have hunif : ∀ a b : LayerVertex (d + 1) (layerSizes n d),
          (repairedLayerWord (by omega) (layerSizes n d)).count a =
          (repairedLayerWord (by omega) (layerSizes n d)).count b :=
        fun a b ↦ by rw [count_repairedLayerWord (by omega), count_repairedLayerWord (by omega)]
      rw [wordGraph_wordPow_eq hk1 hunif, wordGraph_repairedLayerWord_adj_iff (by omega)]
    have hrep : (wordGraph w).Represents w := by
      apply wordGraph_represents
      intro x
      have hmem0 : e.symm x ∈ w0 :=
        (mem_wordPow_iff hk1).mpr
          (List.count_pos_iff.mp (by rw [count_repairedLayerWord (by omega)]; omega))
      exact List.mem_map.mpr ⟨e.symm x, hmem0, e.apply_symm_apply x⟩
    let spine : Fin (d + 1) → Fin n := fun j ↦
      if h0 : j.val = 0 then ⟨0, by omega⟩
      else e (singleLayerVert j h0)
    have hlayer_spine : ∀ j : Fin (d + 1), layer (spine j) = j.val := by
      intro j
      dsimp only [spine, layer]
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceDIte, e, layerEquiv, Equiv.coe_fn_symm_mk,
          show (0 : ℕ) < n - d by omega]
      · simp only [h0, ↓reduceDIte, Equiv.symm_apply_apply]
        rfl
    have heq_spine_of_pos : ∀ x : Fin n, layer x ≠ 0 →
        x = spine ⟨layer x, (e.symm x).1.isLt⟩ := by
      intro x hx
      apply e.symm.injective
      dsimp only [spine]
      simp only [hx, ↓reduceDIte, Equiv.symm_apply_apply]
      exact eq_singleLayerVert_of_ne_zero (e.symm x) hx
    have hspine_adj : ∀ (j : ℕ) (hj : j + 1 < d + 1),
        (wordGraph w).Adj (spine ⟨j, by omega⟩) (spine ⟨j + 1, hj⟩) := by
      intro j hj
      rw [hadj_iff, hlayer_spine, hlayer_spine]
      left; rfl
    have hspine_walk : ∀ (a b : ℕ) (ha : a < d + 1) (hb : b < d + 1), a ≤ b →
        ∃ q : (wordGraph w).Walk (spine ⟨a, ha⟩) (spine ⟨b, hb⟩),
          q.length = b - a ∧ ∀ (j : ℕ) (hj : j < d + 1), a ≤ j → j ≤ b →
            spine ⟨j, hj⟩ ∈ q.support := by
      intro a b ha hb hab
      obtain ⟨r, hr⟩ : ∃ r, b = a + r := ⟨b - a, by omega⟩
      subst hr
      induction r with
      | zero =>
        refine ⟨.nil, by simp, fun j hj h1 h2 ↦ ?_⟩
        have hj_eq : (⟨j, hj⟩ : Fin (d + 1)) = ⟨a, ha⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq]; simp
      | succ r ih =>
        obtain ⟨q, hq_len, hq_sup⟩ := ih (by omega) (by omega)
        have hadj := hspine_adj (a + r) hb
        refine ⟨q.append (.cons hadj .nil), by simp [hq_len], fun j hj h1 h2 ↦ ?_⟩
        rw [SimpleGraph.Walk.mem_support_append_iff]
        by_cases hlt : j ≤ a + r
        · exact Or.inl (hq_sup j hj h1 hlt)
        · have hj_eq : (⟨j, hj⟩ : Fin (d + 1)) = ⟨a + r + 1, hb⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq]; exact Or.inr (by simp)
    have hwalk_any : ∀ x y : Fin n, ∃ q : (wordGraph w).Walk x y, q.length ≤ d := by
      have hcast_walk : ∀ {a b₁ b₂ : Fin n} (h : b₁ = b₂) (q : (wordGraph w).Walk a b₁),
          ∃ q' : (wordGraph w).Walk a b₂, q'.length = q.length :=
        fun h q ↦ by subst h; exact ⟨q, rfl⟩
      have hle_walk : ∀ x y : Fin n, layer x ≤ layer y →
          ∃ q : (wordGraph w).Walk x y, q.length ≤ d := by
        intro x y hxy
        by_cases heq_l : layer x = layer y
        · by_cases hxy_eq : x = y
          · subst hxy_eq; exact ⟨.nil, Nat.zero_le d⟩
          · have hl0 : layer x = 0 := by
              by_contra hne0
              have hx_sp := heq_spine_of_pos x hne0
              have hy_sp := heq_spine_of_pos y (by omega)
              have hfin : (⟨layer x, (e.symm x).1.isLt⟩ : Fin (d + 1)) =
                  ⟨layer y, (e.symm y).1.isLt⟩ := Fin.ext heq_l
              rw [hfin] at hx_sp
              exact hxy_eq (hx_sp.trans hy_sp.symm)
            have h1 : (wordGraph w).Adj x (spine ⟨1, by omega⟩) := by
              rw [hadj_iff, hlayer_spine]; left; dsimp only; omega
            have h2 : (wordGraph w).Adj (spine ⟨1, by omega⟩) y := by
              rw [hadj_iff, hlayer_spine]; right; dsimp only; omega
            exact ⟨.cons h1 (.cons h2 .nil), by simp; omega⟩
        · have hlt_l : layer x < layer y := by omega
          have hy_lt : layer y < d + 1 := (e.symm y).1.isLt
          have hx_lt : layer x + 1 < d + 1 := by omega
          have h1 : (wordGraph w).Adj x (spine ⟨layer x + 1, hx_lt⟩) := by
            rw [hadj_iff, hlayer_spine]; left; rfl
          have hy_spine : spine ⟨layer y, hy_lt⟩ = y := (heq_spine_of_pos y (by omega)).symm
          obtain ⟨q, hq, _⟩ := hspine_walk (layer x + 1) (layer y) hx_lt hy_lt (by omega)
          obtain ⟨q', hq'⟩ := hcast_walk hy_spine q
          exact ⟨.cons h1 q', by simp [hq', hq]; omega⟩
      intro x y
      by_cases hxy : layer x ≤ layer y
      · exact hle_walk x y hxy
      · obtain ⟨q, hq⟩ := hle_walk y x (by omega)
        exact ⟨q.reverse, by simpa using hq⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hconn : (wordGraph w).Connected := by
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      obtain ⟨q, _⟩ := hwalk_any x y
      exact ⟨q⟩
    have hdiam : (wordGraph w).diam = d := by
      have hed_le : (wordGraph w).ediam ≤ d := by
        apply SimpleGraph.ediam_le_of_edist_le
        intro x y
        obtain ⟨q, hq⟩ := hwalk_any x y
        exact (SimpleGraph.edist_le q).trans (by exact_mod_cast hq)
      have hwalk_layer : ∀ {a b : Fin n} (q : (wordGraph w).Walk a b),
          layer b ≤ layer a + q.length := by
        intro a b q
        induction q with
        | nil => simp
        | @cons a c b hac q ih =>
          have h1 := (hadj_iff a c).mp hac
          simp only [SimpleGraph.Walk.length_cons]; omega
      let x0 : Fin n := spine ⟨0, by omega⟩
      let xd : Fin n := spine ⟨d, by omega⟩
      have hge_d : (d : ℕ∞) ≤ (wordGraph w).edist x0 xd := by
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x0 xd
        have hlen := hwalk_layer p
        have h0 : layer x0 = 0 := hlayer_spine ⟨0, by omega⟩
        have hd_l : layer xd = d := hlayer_spine ⟨d, by omega⟩
        have hpd : d ≤ p.length := by omega
        have hed : (wordGraph w).edist x0 xd = ((wordGraph w).dist x0 xd : ℕ∞) :=
          (SimpleGraph.Reachable.coe_dist_eq_edist (hconn x0 xd)).symm
        rw [hed, ← hp]
        exact_mod_cast hpd
      have heq : (wordGraph w).ediam = d :=
        le_antisymm hed_le (hge_d.trans SimpleGraph.edist_le_ediam)
      have hcast : ((wordGraph w).diam : ℕ∞) = d := by
        rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr (by rw [heq]; exact ENat.natCast_ne_top _),
          heq]
      exact Nat.cast_injective hcast
    let p := (d + 2) / 2
    have hfac_w : timestepFactors w =
        (List.finRange (k * p + 1)).map fun t ↦
          (expandAlt n d (decide (t.val % p = 1))
            (pathFactor (n := d + 1) (by omega) k t.val)).map e := by
      rw [timestepFactors_map_equiv e w0, timestepFactors_repairedLayerWord_pow hd2 hdn hk1,
        List.map_map]
      rfl
    have hlife : (wordTemporalGraph w).lifetime = k * p + 1 := by
      rw [lifetime_wordTemporalGraph, hfac_w]; simp
    have hexp : ∀ u : Fin n, (wordTemporalGraph w).Explorable u := by
      intro u
      obtain ⟨p1, hp1_len⟩ := hwalk_any u (spine ⟨1, by omega⟩)
      have hzero_loop : ∀ (m : ℕ) (hm : m ≤ n - d),
          ∃ q : (wordGraph w).Walk (spine ⟨1, by omega⟩) (spine ⟨1, by omega⟩),
            q.length = 2 * m ∧ ∀ x : Fin n, x.val < m → x ∈ q.support := by
        intro m hm
        induction m with
        | zero => exact ⟨.nil, rfl, fun x hx ↦ by omega⟩
        | succ m ih =>
          obtain ⟨q, hq_len, hq_sup⟩ := ih (by omega)
          let xm : Fin n := ⟨m, by omega⟩
          have hlayer_xm : layer xm = 0 := by
            dsimp only [layer, e, layerEquiv, xm]
            simp [show m < n - d by omega]
          have h1 : (wordGraph w).Adj (spine ⟨1, by omega⟩) xm := by
            rw [hadj_iff, hlayer_spine, hlayer_xm]; right; rfl
          have h2 : (wordGraph w).Adj xm (spine ⟨1, by omega⟩) := h1.symm
          refine ⟨q.append (.cons h1 (.cons h2 .nil)), by simp [hq_len]; omega, fun x hx ↦ ?_⟩
          rw [SimpleGraph.Walk.mem_support_append_iff]
          by_cases hxm : x.val < m
          · exact Or.inl (hq_sup x hxm)
          · have hxe : x = xm := Fin.ext (by dsimp [xm]; omega)
            rw [hxe]; exact Or.inr (by simp)
      obtain ⟨p2, hp2_len, hp2_sup⟩ := hzero_loop (n - d) le_rfl
      obtain ⟨p3, hp3_len, hp3_sup⟩ := hspine_walk 1 d (by omega) (by omega) (by omega)
      let pStatic : (wordGraph w).Walk u (spine ⟨d, by omega⟩) := (p1.append p2).append p3
      have hpStatic_len : pStatic.length ≤ 2 * n := by
        simp only [pStatic, SimpleGraph.Walk.length_append, hp2_len, hp3_len]
        omega
      have hpStatic_sup : ∀ v : Fin n, v ∈ pStatic.support := by
        intro v
        simp only [pStatic, SimpleGraph.Walk.mem_support_append_iff]
        by_cases hv : v.val < n - d
        · exact Or.inl (Or.inr (hp2_sup v hv))
        · have hlv_ne : layer v ≠ 0 := by
            simp only [layer, e, layerEquiv, Equiv.coe_fn_symm_mk, hv, ↓reduceDIte]
            omega
          have hv_sp := heq_spine_of_pos v hlv_ne
          have hv_lt : layer v < d + 1 := (e.symm v).1.isLt
          rw [hv_sp]
          exact Or.inr (hp3_sup (layer v) hv_lt (by omega) (by omega))
      let hom : wordGraph w →g (wordTemporalGraph w).underlyingGraph :=
        SimpleGraph.Hom.ofLE (le_of_eq (underlyingGraph_wordTemporalGraph w).symm)
      let pFull : (wordTemporalGraph w).underlyingGraph.Walk u (spine ⟨d, by omega⟩) :=
        pStatic.map hom
      have hpFull_len : pFull.length ≤ k := by
        simpa [pFull, k] using hpStatic_len
      obtain ⟨W, hstart, _, hvis, _⟩ :=
        TemporalWalk.ofStaticWalk_blocks pFull (P := p) (fun q hq {a b} hab ↦ by
          have hq_k : q < k := by omega
          obtain ⟨s, hs⟩ := exists_mem_pathFactor_in_period (n := d + 1) (k := k) (by omega) hq_k
            (e.symm a).1
          have hs_lt : s.val < p := by have := s.isLt; omega
          have hlt : q * p + s.val < (wordTemporalGraph w).lifetime := by
            rw [hlife]
            have hmul : (q + 1) * p ≤ k * p := Nat.mul_le_mul_right p hq_k
            rw [Nat.succ_mul] at hmul; omega
          refine ⟨⟨q * p + s.val, hlt⟩, by change q * p ≤ q * p + s.val; omega,
            by change q * p + s.val < (q + 1) * p; rw [Nat.succ_mul]; omega, ?_⟩
          rw [wordTemporalGraph_snapshot_adj_iff]
          refine ⟨(underlyingGraph_wordTemporalGraph w).symm ▸ hab, Or.inl ?_⟩
          have hget : (timestepFactors w)[q * p + s.val]'(by
              rw [← lifetime_wordTemporalGraph]; exact hlt) =
              (expandAlt n d (decide ((q * p + s.val) % p = 1))
                (pathFactor (n := d + 1) (by omega) k (q * p + s.val))).map e := by
            simp [hfac_w]
          rw [hget]
          have hmem_e : e.symm a ∈ expandAlt n d (decide ((q * p + s.val) % p = 1))
              (pathFactor (n := d + 1) (by omega) k (q * p + s.val)) :=
            mem_expandAlt_of_fst_mem (by
              have hp_eq' : (d + 1 + 1) / 2 = p := by omega
              simpa [hp_eq'] using hs)
          exact List.mem_map.mpr ⟨e.symm a, hmem_e, e.apply_symm_apply a⟩)
      exact (TemporalGraph.explorable_iff _ _).mpr
        ⟨W, hstart, (TemporalWalk.explores_iff W).mpr fun v ↦ hvis v (by
          simpa [pFull, hom, SimpleGraph.Walk.support_map] using hpStatic_sup v)⟩
    refine ⟨w, hrep, hconn, hdiam, hexp, fun W hW ↦ ?_⟩
    have hE_lo : n - 1 ≤ W.stepCount := by
      have := W.card_le_stepCount_add_one hW
      rw [Fintype.card_fin] at this; omega
    have hE_D : W.stepCount ≤ W.duration := W.stepCount_le_duration
    refine layered_duration_mul_bound hd2 hdn (p := p) (by omega) hE_lo hE_D (fun hDpos ↦ ?_)
    refine layered_period_stepCount_bound (wordTemporalGraph w) layer (p := p) (by omega)
      ?_ ?_ W hDpos
    · intro t u v hadj
      rw [wordTemporalGraph_snapshot_adj_iff, hadj_iff] at hadj
      exact hadj.1
    · intro t u v hadj htmod
      rw [wordTemporalGraph_snapshot_adj_iff, hadj_iff] at hadj
      have hget : (timestepFactors w)[t.val]'(by
          rw [← lifetime_wordTemporalGraph]; exact t.isLt) =
          (expandAlt n d (decide (t.val % p = 1))
            (pathFactor (n := d + 1) (by omega) k t.val)).map e := by
        simp [hfac_w]
      rw [hget] at hadj
      have hmem_layer : ∀ x : Fin n,
          x ∈ (expandAlt n d (decide (t.val % p = 1))
            (pathFactor (n := d + 1) (by omega) k t.val)).map e →
          2 * (t.val % p) ≤ layer x + 2 ∧ layer x ≤ 2 * (t.val % p) + 1 := by
        intro x hx
        obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hx
        have hfst : v'.1 ∈ pathFactor (n := d + 1) (by omega) k t.val :=
          mem_expandAlt_fst hv'
        have hp_eq' : (d + 1 + 1) / 2 = p := by omega
        have hb := pathFactor_mem_interior_bounds (n := d + 1) (by omega) k t.val
          (by rwa [hp_eq']) hfst
        rw [hp_eq'] at hb
        simpa [layer] using hb
      rcases hadj.2 with hu_mem | hv_mem
      · have hb := hmem_layer u hu_mem
        rcases hadj.1 with h1 | h2 <;> omega
      · have hb := hmem_layer v hv_mem
        rcases hadj.1 with h1 | h2 <;> omega

end UltimateLowerBound

end Papers.arxiv_2502_07496
