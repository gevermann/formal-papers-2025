module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06003.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neighborhood Balanced $k$-Coloring Decision Language and $\mathrm{NP}$ Membership

Formalizes the fixed-$k$ decision language for Neighborhood Balanced $k$-Coloring
(`kNBCLanguage`) over `SimpleGraph.FinGraph`, non-vacuity separation witnesses
(`completeBalancedBipartiteFin`, `k2FinGraph`), and unconditional $\mathrm{NP}$ membership
(`kNBCLanguage_inNP` under `SimpleGraph.encodeFinGraph`) from `arXiv:2509.06003v2`, under
standard Lean axioms.

## Source correspondence

- `hardness_results_updated.tex:28, 64-65, 73-74`: `kNBCLanguage`,
  `completeBalancedBipartiteFin`, `k2FinGraph`, `exists_mem_and_not_mem_kNBCLanguage`, and
  `kNBCLanguage_inNP`.
-/

public section

namespace Papers.arxiv_2509_06003

open Computability SimpleGraph

/-! ### Section 1: Decision Language and Non-Vacuity Witnesses -/

section Languages

/-- Fixed-$k$ Neighborhood Balanced $k$-Coloring decision language over `SimpleGraph.FinGraph`:
finite simple graphs `I = ⟨n, G⟩` admitting a neighborhood-balanced $k$-coloring
(`hardness_results_updated.tex:28, 64-65`). -/
def kNBCLanguage (k : ℕ) : Set SimpleGraph.FinGraph := {I | AdmitsKNBC I.2 k}

/-- Definitional unfolding of `kNBCLanguage`. -/
lemma kNBCLanguage_def (k : ℕ) :
    kNBCLanguage k = {I : SimpleGraph.FinGraph | AdmitsKNBC I.2 k} := by
  rfl

/-- Membership characterization for `kNBCLanguage`. -/
@[simp, grind =]
lemma mem_kNBCLanguage_iff {k : ℕ} {I : SimpleGraph.FinGraph} :
    I ∈ kNBCLanguage k ↔ AdmitsKNBC I.2 k :=
  Iff.rfl

/-- Concrete positive $k$-NBC witness on `2 * k` vertices: the complete balanced bipartite graph
$K_{k, k}$ with bipartition `{v | v.1 < k}` vs `{v | k ≤ v.1}`. -/
def completeBalancedBipartiteFin (k : ℕ) : SimpleGraph.FinGraph :=
  ⟨2 * k,
    { Adj := fun u v ↦ decide (u.1 < k) ≠ decide (v.1 < k)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }⟩

/-- Concrete negative $k$-NBC witness for all `k ≥ 2`: the complete graph $K_2$. -/
def k2FinGraph : SimpleGraph.FinGraph := ⟨2, ⊤⟩

/-- `completeBalancedBipartiteFin k` belongs to `kNBCLanguage k` for every `1 ≤ k`. -/
theorem completeBalancedBipartiteFin_mem (k : ℕ) (hk : 1 ≤ k) :
    completeBalancedBipartiteFin k ∈ kNBCLanguage k := by
  classical
  rw [mem_kNBCLanguage_iff, admitsKNBC_iff]
  let c : Fin (completeBalancedBipartiteFin k).1 → Fin k := fun u ↦ ⟨u.1 % k, Nat.mod_lt _ hk⟩
  refine ⟨c, (isKNBC_iff _).mpr fun v r₁ r₂ ↦ ?_⟩
  have hcnt : ∀ r : Fin k,
      colorNeighborCount (completeBalancedBipartiteFin k).2 c r v = 1 := by
    intro r
    rw [colorNeighborCount_eq_card_filter]
    by_cases hv : v.1 < k
    · let w₀ : Fin (completeBalancedBipartiteFin k).1 :=
        ⟨k + r.1, by change k + r.1 < 2 * k; omega⟩
      have hflt : ((completeBalancedBipartiteFin k).2.neighborFinset v).filter
          (fun u ↦ c u = r) = {w₀} := by
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        have hadj_iff : (completeBalancedBipartiteFin k).2.Adj v u ↔
            decide (v.1 < k) ≠ decide (u.1 < k) := Iff.rfl
        rw [hadj_iff, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨hadj, hcu⟩
          have hu_ge : k ≤ u.1 := by
            by_contra hlt
            simp [hv, show u.1 < k by omega] at hadj
          have hmod : u.1 % k = r.1 := congrArg Fin.val hcu
          have hu_eq : u.1 = k + r.1 := by
            have := u.2
            change u.1 < 2 * k at this
            have hu_lt : u.1 - k < k := by omega
            have hmod : u.1 % k = r.1 := congrArg Fin.val hcu
            rw [show u.1 = k + (u.1 - k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hu_lt] at hmod
            omega
          exact Fin.ext hu_eq
        · rintro rfl
          refine ⟨by simp [w₀, hv], Fin.ext ?_⟩
          change (k + r.1) % k = r.1
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
      rw [hflt, Finset.card_singleton]
    · let w₀ : Fin (completeBalancedBipartiteFin k).1 :=
        ⟨r.1, by change r.1 < 2 * k; omega⟩
      have hflt : ((completeBalancedBipartiteFin k).2.neighborFinset v).filter
          (fun u ↦ c u = r) = {w₀} := by
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        have hadj_iff : (completeBalancedBipartiteFin k).2.Adj v u ↔
            decide (v.1 < k) ≠ decide (u.1 < k) := Iff.rfl
        rw [hadj_iff, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨hadj, hcu⟩
          have hu_lt : u.1 < k := by
            by_contra hge
            simp [hv, hge] at hadj
          have hmod : u.1 % k = r.1 := congrArg Fin.val hcu
          rw [Nat.mod_eq_of_lt hu_lt] at hmod
          exact Fin.ext hmod
        · rintro rfl
          refine ⟨by simp [w₀, hv, r.2], Fin.ext ?_⟩
          change r.1 % k = r.1
          exact Nat.mod_eq_of_lt r.2
      rw [hflt, Finset.card_singleton]
  rw [hcnt r₁, hcnt r₂]

/-- `k2FinGraph` does not belong to `kNBCLanguage k` for any `k ≥ 2`. -/
theorem k2FinGraph_not_mem {k : ℕ} (hk : 2 ≤ k) : k2FinGraph ∉ kNBCLanguage k := by
  classical
  rw [mem_kNBCLanguage_iff]
  intro hAdm
  let v0 : Fin k2FinGraph.1 := ⟨0, by decide⟩
  let v1 : Fin k2FinGraph.1 := ⟨1, by decide⟩
  have hdvd := admitsKNBC_dvd_degree hAdm v0
  have hdeg : k2FinGraph.2.degree v0 = 1 := by
    have hnb : k2FinGraph.2.neighborFinset v0 = {v1} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      fin_cases u
      · change (⊤ : SimpleGraph (Fin 2)).Adj ⟨0, by decide⟩ ⟨0, by decide⟩ ↔
            (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩
        simp
      · change (⊤ : SimpleGraph (Fin 2)).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ↔
            (⟨1, by decide⟩ : Fin 2) = ⟨1, by decide⟩
        simp
    rw [← k2FinGraph.2.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  rw [hdeg] at hdvd
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

/-- Non-vacuity: `kNBCLanguage k` contains both yes- and no-instances for every `k ≥ 2`. -/
theorem exists_mem_and_not_mem_kNBCLanguage {k : ℕ} (hk : 2 ≤ k) :
    ∃ I₁ I₂ : SimpleGraph.FinGraph, I₁ ∈ kNBCLanguage k ∧ I₂ ∉ kNBCLanguage k :=
  ⟨completeBalancedBipartiteFin k, k2FinGraph,
    completeBalancedBipartiteFin_mem k (by omega), k2FinGraph_not_mem hk⟩

end Languages

/-! ### Section 2: `ArrayMachine` Helpers and One-Hot Witness Encoding -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

section EncodingHelpers

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1
    ext x
    simp
  rw [← hlen, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun i _ _ ↦ by simp, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

private def encodeOneHotColoring (n k : ℕ) (c : Fin n → Fin k) : List Bool :=
  (List.range (n * k)).map fun idx ↦
    if h : idx / k < n then decide ((c ⟨idx / k, h⟩).1 = idx % k) else false

private lemma length_encodeOneHotColoring (n k : ℕ) (c : Fin n → Fin k) :
    (encodeOneHotColoring n k c).length = n * k := by
  simp [encodeOneHotColoring]

private lemma getD_encodeOneHotColoring {n k : ℕ} (hk : 0 < k) (c : Fin n → Fin k)
    (v : Fin n) (r : Fin k) :
    (encodeOneHotColoring n k c).getD (v.1 * k + r.1) false = decide (c v = r) := by
  have hlt : v.1 * k + r.1 < n * k := by
    calc
      v.1 * k + r.1 < v.1 * k + k := Nat.add_lt_add_left r.2 _
      _ = (v.1 + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k v.2
  rw [List.getD_eq_getElem?_getD, encodeOneHotColoring, List.getElem?_eq_getElem (by simp [hlt]),
    Option.getD_some, List.getElem_map, List.getElem_range]
  have hdiv : (v.1 * k + r.1) / k = v.1 := by
    rw [mul_comm v.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, add_zero]
  have hmod : (v.1 * k + r.1) % k = r.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  simp only [hdiv, v.2, ↓reduceDIte, hmod, decide_eq_decide]
  exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩

private lemma count_oneHot_eq_one {n k : ℕ} (hk : 0 < k) (c : Fin n → Fin k) (v : Fin n) :
    ((List.range k).filter fun r ↦
      (encodeOneHotColoring n k c).getD (v.1 * k + r) false).length = 1 := by
  have hflt : (List.range k).filter
      (fun r ↦ (encodeOneHotColoring n k c).getD (v.1 * k + r) false) = [(c v).1] := by
    have hnodup : ((List.range k).filter fun r ↦
        (encodeOneHotColoring n k c).getD (v.1 * k + r) false).Nodup :=
      (List.nodup_range).filter _
    have hmem : ∀ r : ℕ, r ∈ (List.range k).filter
        (fun r ↦ (encodeOneHotColoring n k c).getD (v.1 * k + r) false) ↔ r = (c v).1 := by
      intro r
      simp only [List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hr, hbit⟩
        have h := getD_encodeOneHotColoring hk c v ⟨r, hr⟩
        rw [hbit] at h
        have hc := of_decide_eq_true h.symm
        exact (congrArg Fin.val hc).symm
      · rintro rfl
        refine ⟨(c v).2, ?_⟩
        rw [getD_encodeOneHotColoring hk c v (c v)]
        simp
    rcases l_eq : (List.range k).filter
        (fun r ↦ (encodeOneHotColoring n k c).getD (v.1 * k + r) false) with _ | ⟨x, xs⟩
    · have := (hmem (c v).1).mpr rfl
      rw [l_eq] at this
      simp at this
    · have hx : x = (c v).1 := by
        have h1 : x ∈ x :: xs := List.mem_cons_self
        rw [← l_eq] at h1
        exact (hmem x).mp h1
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = (c v).1 := by
          have h1 : y ∈ (c v).1 :: y :: ys := List.mem_cons_of_mem _ List.mem_cons_self
          rw [← l_eq] at h1
          exact (hmem y).mp h1
        subst hy
        rw [l_eq] at hnodup
        simp at hnodup
  rw [hflt, List.length_singleton]

private lemma sublist_pair_range {a b : ℕ} :
    ∀ m : ℕ, a < b → b < m → ([a, b] : List ℕ).Sublist (List.range m)
  | 0, _, hbm => by omega
  | m + 1, hab, hbm => by
    rw [List.range_succ]
    by_cases hbm' : b < m
    · exact (sublist_pair_range m hab hbm').append (List.nil_sublist [m])
    · obtain rfl : b = m := by omega
      have ha : [a].Sublist (List.range b) := List.singleton_sublist.mpr (List.mem_range.mpr hab)
      exact ha.append (List.Sublist.refl [b])

private lemma exists_coloring_of_oneHot {n k : ℕ} (w : List Bool)
    (hcnt : ∀ v : Fin n, ((List.range k).filter fun r ↦ w.getD (v.1 * k + r) false).length = 1) :
    ∃ c : Fin n → Fin k,
      ∀ (v : Fin n) (r : Fin k), w.getD (v.1 * k + r.1) false = true ↔ c v = r := by
  have hex : ∀ v : Fin n, ∃ r : Fin k, w.getD (v.1 * k + r.1) false = true := by
    intro v
    have hpos : 0 < ((List.range k).filter fun r ↦ w.getD (v.1 * k + r) false).length := by
      rw [hcnt v]; decide
    rcases List.length_pos_iff_exists_mem.mp hpos with ⟨r, hr⟩
    rw [List.mem_filter, List.mem_range] at hr
    exact ⟨⟨r, hr.1⟩, hr.2⟩
  choose c hc using hex
  refine ⟨c, fun v r ↦ ⟨fun hr ↦ ?_, fun h ↦ h ▸ hc v⟩⟩
  by_contra hne
  have hsub : [r.1, (c v).1].Sublist (List.range k) ∨ [(c v).1, r.1].Sublist (List.range k) := by
    have hlt_or : r.1 < (c v).1 ∨ (c v).1 < r.1 :=
      lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h).symm)
    rcases hlt_or with hlt | hlt
    · exact Or.inl (sublist_pair_range k hlt (c v).2)
    · exact Or.inr (sublist_pair_range k hlt r.2)
  have hflt_sub :
      2 ≤ ((List.range k).filter fun t ↦ w.getD (v.1 * k + t) false).length := by
    rcases hsub with hsub | hsub
    · have hs := hsub.filter (fun t ↦ w.getD (v.1 * k + t) false)
      rw [List.filter_cons, hr, List.filter_cons, hc v, List.filter_nil] at hs
      exact (by simp : 2 = [r.1, (c v).1].length).trans_le hs.length_le
    · have hs := hsub.filter (fun t ↦ w.getD (v.1 * k + t) false)
      rw [List.filter_cons, hc v, List.filter_cons, hr, List.filter_nil] at hs
      exact (by simp : 2 = [(c v).1, r.1].length).trans_le hs.length_le
  have hlen1 := hcnt v
  omega

private lemma count_range_oneHot_neighbor {I : SimpleGraph.FinGraph} {k : ℕ}
    (w : List Bool) (c : Fin I.1 → Fin k)
    (hc : ∀ (u : Fin I.1) (r : Fin k), w.getD (u.1 * k + r.1) false = true ↔ c u = r)
    (v : Fin I.1) (r : Fin k) :
    ((List.range I.1).filter fun u ↦
      (SimpleGraph.encodeFinGraph I).getD (v.1 * I.1 + u) false &&
        w.getD (u * k + r.1) false).length =
      colorNeighborCount I.2 c r v := by
  classical
  let p : Fin I.1 → Bool := fun u ↦ decide (I.2.Adj v u) && decide (c u = r)
  have hflt : (List.range I.1).filter (fun u ↦
        (SimpleGraph.encodeFinGraph I).getD (v.1 * I.1 + u) false &&
          w.getD (u * k + r.1) false) =
      (List.range I.1).filter (fun u ↦ if h : u < I.1 then p ⟨u, h⟩ else false) := by
    refine List.filter_congr fun u hu ↦ ?_
    have hlt : u < I.1 := List.mem_range.mp hu
    simp only [hlt, ↓reduceDIte, p, encodeFinGraph_getD_entry I v ⟨u, hlt⟩]
    have hw : w.getD (u * k + r.1) false = decide (c ⟨u, hlt⟩ = r) :=
      Bool.eq_iff_iff.mpr (by simpa using hc ⟨u, hlt⟩ r)
    rw [hw]
  rw [hflt, count_range_finset_filter, colorNeighborCount_eq_card_filter]
  congr 1
  ext u
  simp [p, SimpleGraph.mem_neighborFinset]

end EncodingHelpers

/-! ### Section 3: Unconditional $\mathrm{NP}$ Membership of $k$-NBC -/

section NPMembership

/-- For every fixed `k ≥ 1`, `kNBCLanguage k` belongs to `InNP SimpleGraph.encodeFinGraph`
(`hardness_results_updated.tex:73-74`). -/
theorem kNBCLanguage_inNP (k : ℕ) (hk : 1 ≤ k) :
    InNP SimpleGraph.encodeFinGraph (kNBCLanguage k) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encV := encodeProdList enc unaryUnit
  let encVR := encodeProdList encV unaryUnit
  let encVU := encodeProdList encVR unaryUnit
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ SimpleGraph.encodeFinGraph p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.2) :=
    psnd
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    ((pfst.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)).comp
      computableInPolyTime_isqrt_unary).of_eq fun p ↦ by
        dsimp only [Function.comp_apply]
        rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hlenCheck : ComputableInPolyTime enc encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦ decide (p.1.1 * k ≤ p.2.length)) :=
    ple (pmul hN (pconst k))
      (hw.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  have hwV' : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.1.2) :=
    pfst.comp hw
  have hvV : ComputableInPolyTime encV unaryUnit
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.2) :=
    psnd
  have hOneHot : ComputableInPolyTime enc encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦
        (List.range p.1.1).all fun v ↦
          decide (((List.range k).filter fun r ↦ p.2.getD (v * k + r) false).length = 1)) :=
    hN.forall_lt (peq
      ((pconst (α := (SimpleGraph.FinGraph × List Bool) × ℕ) (ea := encV) k).count_lt
        (pgetD (pfst.comp hwV') (padd (pmul (pfst.comp hvV) (pconst k)) psnd)))
      (pconst 1))
  -- Build balanced-neighbor check: ∀ v < N, ∀ r < k, count(N(v) ∩ c⁻¹(r)) = count(N(v) ∩ c⁻¹(0))
  have hG_VRU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph s.1.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp hG
  have hN_VRU : ComputableInPolyTime encVU unaryUnit
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp hN
  have hw_VRU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.2) :=
    (pfst.comp (pfst.comp pfst)).comp hw
  have hv_VRU : ComputableInPolyTime encVU unaryUnit
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ s.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hr_VRU : ComputableInPolyTime encVU unaryUnit
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ s.1.2) :=
    pfst.comp psnd
  have hu_VRU : ComputableInPolyTime encVU unaryUnit
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ s.2) :=
    psnd
  have hadj_VRU : ComputableInPolyTime encVU encodeBool
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        (SimpleGraph.encodeFinGraph s.1.1.1.1).getD (s.1.1.2 * s.1.1.1.1.1 + s.2) false) :=
    pgetD hG_VRU (padd (pmul hv_VRU hN_VRU) hu_VRU)
  have hcolR_VRU : ComputableInPolyTime encVU encodeBool
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        s.1.1.1.2.getD (s.2 * k + s.1.2) false) :=
    pgetD hw_VRU (padd (pmul hu_VRU (pconst k)) hr_VRU)
  have hcol0_VRU : ComputableInPolyTime encVU encodeBool
      (fun s : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        s.1.1.1.2.getD (s.2 * k + 0) false) :=
    pgetD hw_VRU (padd (pmul hu_VRU (pconst k)) (pconst 0))
  have hN_VR : ComputableInPolyTime encVR unaryUnit
      (fun r : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    (pfst.comp pfst).comp hN
  have hBal : ComputableInPolyTime enc encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦
        (List.range p.1.1).all fun v ↦
          (List.range k).all fun r ↦
            decide
              (((List.range p.1.1).filter fun u ↦
                (SimpleGraph.encodeFinGraph p.1).getD (v * p.1.1 + u) false &&
                  p.2.getD (u * k + r) false).length =
               ((List.range p.1.1).filter fun u ↦
                (SimpleGraph.encodeFinGraph p.1).getD (v * p.1.1 + u) false &&
                  p.2.getD (u * k + 0) false).length)) :=
    hN.forall_lt ((pconst k).forall_lt (peq
      (hN_VR.count_lt (hadj_VRU.and hcolR_VRU))
      (hN_VR.count_lt (hadj_VRU.and hcol0_VRU))))
  refine inNP_iff.mpr ⟨Polynomial.C k * Polynomial.X, _, (hlenCheck.and hOneHot).and hBal,
    fun I ↦ ?_⟩
  simp only [mem_kNBCLanguage_iff, admitsKNBC_iff, isKNBC_iff, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨encodeOneHotColoring I.1 k c, ?_, ?_, ?_⟩
    · rw [length_encodeOneHotColoring]
      cases hI : I.1 with
      | zero => simp
      | succ m =>
        have hle : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
        exact (Nat.mul_le_mul_right k hle).trans_eq (mul_comm _ _)
    · refine ⟨by rw [length_encodeOneHotColoring], fun v hv ↦ ?_⟩
      exact count_oneHot_eq_one hk c ⟨v, hv⟩
    · intro v hv r hr
      rw [count_range_oneHot_neighbor (encodeOneHotColoring I.1 k c) c
          (fun u t ↦ by
            rw [getD_encodeOneHotColoring hk c u t]
            simp) ⟨v, hv⟩ ⟨r, hr⟩,
        count_range_oneHot_neighbor (encodeOneHotColoring I.1 k c) c
          (fun u t ↦ by
            rw [getD_encodeOneHotColoring hk c u t]
            simp) ⟨v, hv⟩ ⟨0, hk⟩]
      exact hc ⟨v, hv⟩ ⟨r, hr⟩ ⟨0, hk⟩
  · rintro ⟨w, _, ⟨_, hone⟩, hbal⟩
    obtain ⟨c, hc⟩ := exists_coloring_of_oneHot w fun v ↦ hone v.1 v.2
    refine ⟨c, fun v r₁ r₂ ↦ ?_⟩
    have h1 := count_range_oneHot_neighbor w c hc v r₁
    have h2 := count_range_oneHot_neighbor w c hc v r₂
    have h01 := hbal v.1 v.2 r₁.1 r₁.2
    have h02 := hbal v.1 v.2 r₂.1 r₂.2
    rw [← h1, ← h2, h01, h02]

end NPMembership

end Papers.arxiv_2509_06003
