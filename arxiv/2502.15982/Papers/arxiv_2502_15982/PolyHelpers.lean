module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.Constructions

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Combinator Helpers (`arXiv:2502.15982`)

Provides paper-local `ComputableInPolyTime` combinators, graph-encoding bit-lookup lemmas, list
indexing helpers (`getD_map_range`, `getD_append_left`, `getD_append_right`), and finite
cardinality helpers shared across the complexity and algorithmic modules of
`Papers.arxiv_2502_15982`.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section PolyCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

lemma pset {f : α → List Bool} {g : α → ℕ} {h : α → Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g)
    (hh : ComputableInPolyTime ea encodeBool h) :
    ComputableInPolyTime ea id (fun x ↦ (f x).set (g x) (h x)) :=
  ((hf.prodMk hg).prodMk hh).comp computableInPolyTime_list_set

end PolyCombinators

lemma polyTime_map_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → List βΓ} (hf : ComputableInPolyTime ea id f) {g : α → β}
    (hfg : ∀ x, eb (g x) = f x) : ComputableInPolyTime ea eb g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun x ↦ by rw [hfg x]; exact M.outputsFun x }⟩

lemma polyTime_reencode_out {α β₁ β₂ αΓ βΓ : Type} {ea : α → List αΓ}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ} {f : α → β₁} {g : α → β₂}
    (hf : ComputableInPolyTime ea eb₁ f) (hfg : ∀ x, eb₂ (g x) = eb₁ (f x)) :
    ComputableInPolyTime ea eb₂ g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun x ↦ by rw [hfg x]; exact M.outputsFun x }⟩

lemma polyTime_comp_encode {α β γ αΓ γΓ : Type} {ea : α → List αΓ}
    {ea' : β → List αΓ} {ec : γ → List γΓ} {g : α → β} (hg : ∀ x, ea x = ea' (g x))
    {f : β → γ} (hf : ComputableInPolyTime ea' ec f) :
    ComputableInPolyTime ea ec (f ∘ g) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun x ↦ by rw [hg x]; exact M.outputsFun (g x) }⟩

lemma encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := fun p₁ p₂ h ↦ by
  have h1 : ea p₁.1 = ea p₂.1 := by
    simpa [encodeProdList_def, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have h2 : eb p₁.2 = eb p₂.2 := by
    simpa [encodeProdList_def, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (ha h1) (hb h2)

lemma polyTime_finGraph {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit n)
    {adj : (α × ℕ) × ℕ → Bool}
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool adj)
    {F : α → SimpleGraph.FinGraph}
    (hF : ∀ x, SimpleGraph.encodeFinGraph (F x) =
      (List.range (n x)).flatMap fun u ↦ (List.range (n x)).map fun v ↦ adj ((x, u), v)) :
    ComputableInPolyTime ea SimpleGraph.encodeFinGraph F :=
  polyTime_map_eq (hn.build_flatMap_bool ((pfst.comp hn).build_bool_list hadj)) hF

lemma polyTime_finSymmetricDigraph {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit n)
    {adj : (α × ℕ) × ℕ → Bool}
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool adj)
    {F : α → FinSymmetricDigraph}
    (hF : ∀ x, encodeFinSymmetricDigraph (F x) =
      (List.range (n x)).flatMap fun u ↦ (List.range (n x)).map fun v ↦ adj ((x, u), v)) :
    ComputableInPolyTime ea encodeFinSymmetricDigraph F :=
  polyTime_map_eq (hn.build_flatMap_bool ((pfst.comp hn).build_bool_list hadj)) hF

lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

lemma encodeFinSymmetricDigraph_getD_entry (D : FinSymmetricDigraph) (i j : Fin D.1) :
    (encodeFinSymmetricDigraph D).getD (i.1 * D.1 + j.1) false =
      let _ := Classical.decRel D.2.1.Adj; decide (D.2.1.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, encodeFinSymmetricDigraph_def,
    getElem?_flatMap_const (m := D.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

lemma count_range_ncard (n : ℕ) (f : ℕ → Bool) (S : Set (Fin n))
    (hS : ∀ u : Fin n, f u.1 = true ↔ u ∈ S) :
    ((List.range n).filter f).length = S.ncard := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hnodup : ((List.finRange n).filter (f ∘ Fin.val)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← hfin, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup hnodup,
    ← Set.ncard_coe_finset]
  congr 1; ext u; simp [hS u]

lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

lemma subset_card_eq_of_le {α : Type*} [Finite α] {S : Set α} {t : ℕ}
    (ht : t ≤ S.ncard) : ∃ T : Set α, T ⊆ S ∧ T.ncard = t := by
  classical
  have hfin : (Set.toFinite S).toFinset.card = S.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  obtain ⟨F, hFS, hFc⟩ := Finset.exists_subset_card_eq (hfin.symm ▸ ht)
  exact ⟨(F : Set α), by simpa [Set.Finite.coe_toFinset] using Finset.coe_subset.mpr hFS,
    by rw [Set.ncard_coe_finset, hFc]⟩

lemma mul_add_inj {N a b c d : ℕ} (hb : b < N) (hd : d < N)
    (h : a * N + b = c * N + d) : a = c ∧ b = d := by
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a * N + N ≤ c * N := by nlinarith
      omega
    · have : c * N + N ≤ a * N := by nlinarith
      omega
  exact ⟨hac, by subst hac; omega⟩

lemma getD_map_range {β : Type*} (n : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

lemma getD_replicate {β : Type*} (n : ℕ) (x d : β) {i : ℕ} (hi : i < n) :
    (List.replicate n x).getD i d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp [hi]

lemma getD_append_left {β : Type*} (L₁ L₂ : List β) (d : β) {i : ℕ}
    (hi : i < L₁.length) : (L₁ ++ L₂).getD i d = L₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right {β : Type*} (L₁ L₂ : List β) (d : β) {i : ℕ}
    (hi : L₁.length ≤ i) : (L₁ ++ L₂).getD i d = L₂.getD (i - L₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma getD_set_eq {β : Type*} (L : List β) (k : ℕ) (x d : β) (hk : k < L.length)
    (i : ℕ) : (L.set k x).getD i d = if i = k then x else L.getD i d := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_set]
    simp only [Option.getD_some, eq_comm]
  · have hne : i ≠ k := fun h ↦ hi (h ▸ hk)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp [hne]

lemma getD_set_of_length_le {β : Type*} (L : List β) (k : ℕ) (x d : β)
    (hk : L.length ≤ k) (i : ℕ) : (L.set k x).getD i d = L.getD i d := by
  by_cases hi : i < L.length
  · have hne : k ≠ i := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_set_ne hne]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

lemma filter_length_le_add_one {α : Type*} (v : α) (P₁ P₂ : α → Bool)
    (h : ∀ a, a ≠ v → P₁ a = P₂ a) {L : List α} (hnd : L.Nodup) :
    (L.filter P₁).length ≤ (L.filter P₂).length + 1 := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases hav : a = v
    · subst hav
      have hflt : as.filter P₁ = as.filter P₂ :=
        List.filter_congr fun x hx ↦ h x (fun heq ↦ hnd.1 (heq ▸ hx))
      simp only [List.filter_cons, hflt]
      cases P₁ a <;> cases P₂ a <;> simp; omega
    · have hpa := h a hav
      simp only [List.filter_cons, hpa]
      have hsub := ih hnd.2
      cases P₂ a <;> simp <;> omega

lemma polyTime_finGraph_n :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun G : SimpleGraph.FinGraph ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
      simp [SimpleGraph.length_encodeFinGraph]

lemma polyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

lemma polyTime_finSymmetricDigraph_n :
    ComputableInPolyTime encodeFinSymmetricDigraph unaryUnit (fun D : FinSymmetricDigraph ↦ D.1) :=
  ((computableInPolyTime_length encodeFinSymmetricDigraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun D ↦ by
      simp [length_encodeFinSymmetricDigraph]

lemma polyTime_finSymmetricDigraph_bits :
    ComputableInPolyTime encodeFinSymmetricDigraph (id : List Bool → List Bool)
      encodeFinSymmetricDigraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

lemma polyTime_list_append {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

lemma polyTime_list_replicate {α αΓ : Type} {ea : α → List αΓ}
    {n : α → ℕ} {b : α → Bool} (hn : ComputableInPolyTime ea unaryUnit n)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

lemma polyTime_pow_const (d : ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ n ^ d) := by
  induction d with
  | zero => exact (pconst 1).of_eq fun _ ↦ rfl
  | succ d ih =>
    exact (pmul (computableInPolyTime_id unaryUnit) ih).of_eq fun n ↦ (pow_succ' n d).symm

lemma polyTime_minLt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).filter fun i ↦
        !((List.range (i + 1)).any fun u ↦ P (x, u))).length) := by
  let enc := encodeProdList ea unaryUnit
  have hlt : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (α × ℕ) × ℕ ↦ P (q.1.1, q.2)) :=
    ((pfst.comp pfst).prodMk psnd).comp hP
  have hany := (psnd.comp computableInPolyTime_succ_unary).exists_lt hlt
  exact hbound.count_lt hany.not

lemma minLt_spec (b : ℕ) (P : ℕ → Bool) (hex : ∃ u < b, P u = true) :
    let u₀ := ((List.range b).filter fun i ↦ !((List.range (i + 1)).any fun u ↦ P u)).length
    u₀ < b ∧ P u₀ = true ∧ ∀ v < u₀, P v = false := by
  classical
  let u₀ := Nat.find hex
  have hu₀_spec : u₀ < b ∧ P u₀ = true := Nat.find_spec hex
  have hu₀_min : ∀ v < u₀, P v = false := fun v hv ↦
    Bool.eq_false_iff.mpr fun hp ↦ Nat.find_min hex hv ⟨hv.trans hu₀_spec.1, hp⟩
  have hflt : (List.range b).filter (fun i ↦ !((List.range (i + 1)).any fun u ↦ P u)) =
      List.range u₀ := by
    have hpref : List.range b = List.range u₀ ++ (List.range b).drop u₀ := by
      conv_lhs =>
        rw [← List.take_append_drop u₀ (List.range b), List.take_range,
          Nat.min_eq_left hu₀_spec.1.le]
    rw [hpref, List.filter_append]
    have hL : (List.range u₀).filter (fun i ↦ !((List.range (i + 1)).any fun u ↦ P u)) =
        List.range u₀ := List.filter_eq_self.mpr fun i hi ↦ by
      simp only [List.mem_range] at hi
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
      exact fun u hu ↦ Bool.eq_false_iff.mp (hu₀_min u (by omega))
    have hR : ((List.range b).drop u₀).filter (fun i ↦ !((List.range (i + 1)).any fun u ↦ P u)) =
        [] := List.filter_eq_nil_iff.mpr fun i hi ↦ by
      have hmem : i ∈ List.range b := List.mem_of_mem_drop hi
      have hge : u₀ ≤ i := by
        obtain ⟨k, _, hget⟩ := List.mem_iff_getElem.mp hi
        rw [List.getElem_drop, List.getElem_range] at hget; omega
      simp only [Bool.not_eq_true']
      exact fun h ↦ by
        have : (List.range (i + 1)).any (fun u ↦ P u) = true :=
          List.any_eq_true.mpr ⟨u₀, List.mem_range.mpr (by omega), hu₀_spec.2⟩
        exact Bool.noConfusion (h.symm.trans this)
    rw [hL, hR, List.append_nil]
  simp only
  rw [hflt, List.length_range]
  exact ⟨hu₀_spec.1, hu₀_spec.2, hu₀_min⟩

lemma ncard_setOf_eq_sum {α : Type*} [Fintype α] (P : α → Bool) :
    ({x : α | P x = true}).ncard = ∑ x : α, if P x then 1 else 0 := by
  classical
  have hs : ({x : α | P x = true} : Set α) = ((Finset.univ.filter fun x ↦ P x = true) : Set α) := by
    ext x; simp
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]

end Papers.arxiv_2502_15982
