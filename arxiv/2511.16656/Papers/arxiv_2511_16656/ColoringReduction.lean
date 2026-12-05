module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2511_16656.IterationBounds
public import Papers.arxiv_2511_16656.PathColoring

import Papers.arxiv_2511_16656.SubgraphLemma

/-!
# High-Degree Peeling and Iterative Path-Free Edge Coloring (`sec:main-pf`)

Formalization of the iterative `P_k`-free edge-coloring construction from Section 5
(`sec:main-pf`, `main.tex:512-622`) of `arXiv:2511.16656` (v2), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2511_16656.peelHighDeg`: iterative high-degree vertex peeling with degree
  invariant and potential-bounded vertex count.
* `Papers.arxiv_2511_16656.exists_edgeLabeling_no_pathGraph_of_le`: every finite graph with
  at most `c₀ r^2 (log r) k` edges (`r ≥ R_big`, `k ≥ 200 log r`) admits an `r`-edge-colouring
  avoiding monochromatic `P_k`.
-/

namespace Papers.arxiv_2511_16656

public section

open Finset SimpleGraph

private lemma labelGraph_le_of_map {V α β : Type*} {G₁ G₂ : SimpleGraph V}
    (C₁ : G₁.EdgeLabeling α) (C₂ : G₂.EdgeLabeling β) (a : α) (b : β)
    (h : ∀ u v (h₁ : G₁.Adj u v), C₁.get u v h₁ = a → ∃ h₂ : G₂.Adj u v, C₂.get u v h₂ = b) :
    C₁.labelGraph a ≤ C₂.labelGraph b := fun u v hadj ↦ by
  obtain ⟨h₁, hcol⟩ := (EdgeLabeling.labelGraph_adj u v).mp hadj
  obtain ⟨h₂, hcol₂⟩ := h u v h₁ ((EdgeLabeling.get_eq C₁ u v h₁).trans hcol)
  exact (EdgeLabeling.labelGraph_adj u v).mpr ⟨h₂, (EdgeLabeling.get_eq C₂ u v h₂).symm.trans hcol₂⟩

private noncomputable def glueEdgeLabeling {V : Type*} (H G : SimpleGraph V)
    [DecidableRel H.Adj] {c₁ c₂ : ℕ}
    (C₁ : H.EdgeLabeling (Fin c₁)) (C₂ : (edgeDiff G H).EdgeLabeling (Fin c₂)) :
    G.EdgeLabeling (Fin (c₁ + c₂)) :=
  EdgeLabeling.mk (fun u v hadj ↦ if hH : H.Adj u v then
    ⟨(C₁.get u v hH).val, Nat.lt_of_lt_of_le (C₁.get u v hH).isLt (Nat.le_add_right _ _)⟩
    else ⟨c₁ + (C₂.get u v ((edgeDiff_adj G H u v).mpr ⟨hadj, hH⟩)).val,
      Nat.add_lt_add_left (C₂.get u v ((edgeDiff_adj G H u v).mpr ⟨hadj, hH⟩)).isLt c₁⟩)
    fun u v h ↦ by
      by_cases hH : H.Adj u v
      · have hH' : H.Adj v u := hH.symm; split_ifs
        exact Fin.ext (congrArg (Fin.val : Fin c₁ → ℕ) (C₁.get_comm u v hH'))
      · have hH' : ¬ H.Adj v u := fun h' ↦ hH h'.symm; split_ifs
        exact Fin.ext (congrArg (fun x : Fin c₂ ↦ c₁ + x.val)
          (C₂.get_comm u v ((edgeDiff_adj G H v u).mpr ⟨h.symm, hH'⟩)))

private lemma glueEdgeLabeling_free {V : Type*} (H G : SimpleGraph V)
    [DecidableRel H.Adj] {c₁ c₂ k : ℕ}
    (C₁ : H.EdgeLabeling (Fin c₁)) (C₂ : (edgeDiff G H).EdgeLabeling (Fin c₂))
    (h₁ : ∀ a : Fin c₁, ¬ (pathGraph k ⊑ C₁.labelGraph a))
    (h₂ : ∀ b : Fin c₂, ¬ (pathGraph k ⊑ C₂.labelGraph b)) :
    ∀ c : Fin (c₁ + c₂), ¬ (pathGraph k ⊑ (glueEdgeLabeling H G C₁ C₂).labelGraph c) := fun c ↦ by
  by_cases hc : c.val < c₁
  · refine fun hcon ↦ h₁ ⟨c.val, hc⟩ (hcon.mono_right (labelGraph_le_of_map _ C₁ c ⟨c.val, hc⟩ ?_))
    intro u v hG hcol; dsimp only [glueEdgeLabeling] at hcol; rw [EdgeLabeling.get_mk] at hcol
    split_ifs at hcol with hH
    · exact ⟨hH, Fin.ext (by simpa using congrArg Fin.val hcol)⟩
    · have := congrArg Fin.val hcol; dsimp at this; omega
  · refine fun hcon ↦ h₂ ⟨c.val - c₁, by omega⟩
      (hcon.mono_right (labelGraph_le_of_map _ C₂ c ⟨c.val - c₁, by omega⟩ ?_))
    intro u v hG hcol; dsimp only [glueEdgeLabeling] at hcol; rw [EdgeLabeling.get_mk] at hcol
    split_ifs at hcol with hH
    · have := (C₁.get u v hH).isLt; have := congrArg Fin.val hcol; dsimp at *; omega
    · have := congrArg Fin.val hcol; dsimp at this
      exact ⟨(edgeDiff_adj G H u v).mpr ⟨hG, hH⟩, Fin.ext (by dsimp; omega)⟩

private lemma compRight_castLE_free {V : Type*} {G : SimpleGraph V} {c₁ c₂ k : ℕ}
    (hk : 2 ≤ k) (hle : c₁ ≤ c₂) (C : G.EdgeLabeling (Fin c₁))
    (hC : ∀ a : Fin c₁, ¬ (pathGraph k ⊑ C.labelGraph a)) :
    ∀ b : Fin c₂, ¬ (pathGraph k ⊑ (C.compRight (Fin.castLE hle)).labelGraph b) := fun b ↦ by
  by_cases hb : b.val < c₁
  · refine fun hcon ↦ hC ⟨b.val, hb⟩ (hcon.mono_right (labelGraph_le_of_map _ C b ⟨b.val, hb⟩ ?_))
    intro u v hG hcol
    rw [EdgeLabeling.get_eq, EdgeLabeling.compRight_apply] at hcol
    have hval : (C.get u v hG).val = b.val := congrArg Fin.val hcol
    exact ⟨hG, Fin.ext hval⟩
  · rintro ⟨f⟩
    have hadj : (pathGraph k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨hG, hcol⟩ := (EdgeLabeling.labelGraph_adj _ _).mp (f.toHom.map_adj hadj)
    rw [EdgeLabeling.compRight_apply] at hcol
    have := (C ⟨s(f ⟨0, by omega⟩, f ⟨1, by omega⟩), hG⟩).isLt
    have := congrArg Fin.val hcol; dsimp at this; omega

private lemma card_edgeFinset_induceSpan_erase_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (F₀ : SimpleGraph V) [DecidableRel F₀.Adj] (S : Finset V) {v : V} (_hv : v ∈ S) :
    #(induceSpan F₀ (S.erase v)).edgeFinset + (induceSpan F₀ S).degree v =
      #(induceSpan F₀ S).edgeFinset := by
  have hle : induceSpan F₀ (S.erase v) ≤ induceSpan F₀ S := fun _ _ h ↦ by
    obtain ⟨hF, hx, hy⟩ := (induceSpan_adj F₀ _ _ _).mp h
    exact (induceSpan_adj F₀ S _ _).mpr ⟨hF, mem_of_mem_erase hx, mem_of_mem_erase hy⟩
  have hadd := card_edgeFinset_add_edgeDiff hle
  have hdiff : (edgeDiff (induceSpan F₀ S) (induceSpan F₀ (S.erase v))).edgeFinset =
      (induceSpan F₀ S).incidenceFinset v := by
    ext e; induction e using Sym2.ind with | h x y =>
      simp only [mem_edgeFinset, mem_edgeSet, edgeDiff_adj, induceSpan_adj, mem_incidenceFinset,
        mk'_mem_incidenceSet_iff, mem_erase]; tauto
  rwa [hdiff, SimpleGraph.card_incidenceFinset_eq_degree] at hadd

private lemma peel_step_one_le {β₀ c₀ r k : ℝ} {m₁ m₂ deg : ℕ}
    (hβ₀ : 0 < β₀) (hc₀ : 0 < c₀) (hr : 0 < r) (hk : 0 < k) (hlog : 0 < Real.log r)
    (hdeg_gt : β₀ * ((m₁ : ℝ) / (c₀ * r ^ 2 * Real.log r * k)) ^ ((8 : ℝ) / 9) * r * Real.log r <
      (deg : ℝ)) (hsum : m₂ + deg = m₁) :
    (1 : ℝ) ≤ (9 * r * k * c₀ ^ ((8 : ℝ) / 9) / β₀) *
      (((m₁ : ℝ) / (r ^ 2 * Real.log r * k)) ^ ((1 : ℝ) / 9) -
       ((m₂ : ℝ) / (r ^ 2 * Real.log r * k)) ^ ((1 : ℝ) / 9)) := by
  set D : ℝ := r ^ 2 * Real.log r * k; have hD : 0 < D := by positivity
  have hdeg_pos : 0 < deg := Nat.cast_pos.mp <|
    (by positivity : 0 ≤ β₀ * ((m₁ : ℝ) / (c₀ * r ^ 2 * Real.log r * k)) ^ ((8 : ℝ) / 9) *
      r * Real.log r).trans_lt hdeg_gt
  have hm₁_pos : 0 < m₁ := by omega
  set a : ℝ := (m₁ : ℝ) / D; set b : ℝ := (m₂ : ℝ) / D
  have hab : a - b = (deg : ℝ) / D := by
    have hm : (m₂ : ℝ) + (deg : ℝ) = (m₁ : ℝ) := by exact_mod_cast hsum
    dsimp [a, b]; rw [← sub_div, show (m₁ : ℝ) - (m₂ : ℝ) = (deg : ℝ) by linarith]
  have hstep : β₀ * (a / c₀) ^ ((8 : ℝ) / 9) * r * Real.log r ≤ (a - b) * D := by
    rw [hab, div_mul_cancel₀ _ hD.ne']
    exact (show (m₁ : ℝ) / (c₀ * r ^ 2 * Real.log r * k) = a / c₀ by dsimp [a, D]; ring) ▸
      hdeg_gt.le
  exact deleted_step_bound hβ₀ hc₀ hr hk hlog (div_pos (Nat.cast_pos.mpr hm₁_pos) hD)
    (div_nonneg (Nat.cast_nonneg _) hD.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₂ ≤ m₁)) hD.le)
    (by dsimp [D] at hstep; linarith)

private lemma peelAux {V : Type*} [Fintype V] [DecidableEq V]
    (F₀ : SimpleGraph V) [DecidableRel F₀.Adj]
    {β₀ c₀ : ℝ} (hβ₀ : 0 < β₀) (hc₀ : 0 < c₀) {r k : ℕ} (hr : 1 < r) (hk : 0 < k) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → ∃ S_out : Finset V, S_out ⊆ S ∧
      (∀ v ∈ S_out, ((induceSpan F₀ S_out).degree v : ℝ) ≤
        β₀ * ((#(induceSpan F₀ S_out).edgeFinset : ℝ) /
        (c₀ * (r : ℝ) ^ 2 * Real.log r * k)) ^ ((8 : ℝ) / 9) * r * Real.log r) ∧
      ((S \ S_out).card : ℝ) ≤ (9 * (r : ℝ) * k * c₀ ^ ((8 : ℝ) / 9) / β₀) *
        (((#(induceSpan F₀ S).edgeFinset : ℝ) / ((r : ℝ) ^ 2 * Real.log r * k)) ^ ((1 : ℝ) / 9) -
         ((#(induceSpan F₀ S_out).edgeFinset : ℝ) / ((r : ℝ) ^ 2 * Real.log r * k)) ^
            ((1 : ℝ) / 9)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS
    by_cases hdone : ∀ v ∈ S, ((induceSpan F₀ S).degree v : ℝ) ≤
        β₀ * ((#(induceSpan F₀ S).edgeFinset : ℝ) /
          (c₀ * (r : ℝ) ^ 2 * Real.log r * k)) ^ ((8 : ℝ) / 9) * r * Real.log r
    · exact ⟨S, Subset.rfl, hdone, by simp⟩
    · push Not at hdone; obtain ⟨v, hvS, hv_deg⟩ := hdone
      obtain ⟨S_out, hS_out_sub, hdeg_out, hcard_out⟩ :=
        ih _ (hS ▸ Finset.card_erase_lt_of_mem hvS) (S.erase v) rfl
      refine ⟨S_out, hS_out_sub.trans (Finset.erase_subset v S), hdeg_out, ?_⟩
      have hsdiff : S \ S_out = insert v ((S.erase v) \ S_out) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨hxS, hxO⟩ ↦ if h : x = v then Or.inl h else Or.inr ⟨⟨h, hxS⟩, hxO⟩,
          fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨hvS, fun hm ↦ Finset.notMem_erase v S (hS_out_sub hm)⟩)
            fun ⟨⟨_, hxS⟩, hxO⟩ ↦ ⟨hxS, hxO⟩⟩
      rw [hsdiff, Finset.card_insert_of_notMem
        (fun h ↦ Finset.notMem_erase v S (Finset.mem_sdiff.mp h).1)]; push_cast
      exact (add_le_add hcard_out (peel_step_one_le hβ₀ hc₀ hr_pos hk_r hlog_pos hv_deg
        (card_edgeFinset_induceSpan_erase_add_degree F₀ S hvS))).trans_eq (by ring)

/-- High-degree vertex peeling (`main.tex:525-546`, `585-599`): repeatedly removes vertices of
degree strictly exceeding `β₀ (e(F_S) / (c₀ r^2 log r k))^(8/9) r log r`. -/
theorem peelHighDeg {V : Type*} [Fintype V]
    (F₀ : SimpleGraph V) [DecidableRel F₀.Adj]
    {β₀ c₀ : ℝ} (hβ₀ : 0 < β₀) (hc₀ : 0 < c₀) {r k : ℕ} (hr : 1 < r) (hk : 0 < k) :
    ∃ (G_out : SimpleGraph V) (_ : DecidableRel G_out.Adj) (V_del : Finset V),
      G_out ≤ F₀ ∧ (G_out.maxDegree : ℝ) ≤ β₀ * ((#G_out.edgeFinset : ℝ) /
        (c₀ * (r : ℝ) ^ 2 * Real.log r * k)) ^ ((8 : ℝ) / 9) * r * Real.log r ∧
      (∀ u v, (edgeDiff F₀ G_out).Adj u v → u ∈ V_del ∨ v ∈ V_del) ∧
      (V_del.card : ℝ) ≤ (9 * (r : ℝ) * k * c₀ ^ ((8 : ℝ) / 9) / β₀) *
        (((#F₀.edgeFinset : ℝ) / ((r : ℝ) ^ 2 * Real.log r * k)) ^ ((1 : ℝ) / 9) -
         ((#G_out.edgeFinset : ℝ) / ((r : ℝ) ^ 2 * Real.log r * k)) ^ ((1 : ℝ) / 9)) := by
  classical
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr)
  obtain ⟨S_out, _, hdeg_out, hcard_out⟩ :=
    peelAux F₀ hβ₀ hc₀ hr hk (Finset.univ : Finset V).card Finset.univ rfl
  let G_out : SimpleGraph V := induceSpan F₀ S_out
  refine ⟨G_out, inferInstance, Finset.univ \ S_out, induceSpan_le F₀ S_out, ?_, ?_, ?_⟩
  · cases isEmpty_or_nonempty V with
    | inl => simp only [SimpleGraph.maxDegree_of_subsingleton, Nat.cast_zero]; positivity
    | inr => obtain ⟨v, hv⟩ := G_out.exists_maximal_degree_vertex; rw [hv]
             by_cases hvS : v ∈ S_out
             · exact hdeg_out v hvS
             · rw [degree_induceSpan_eq_zero_of_notMem F₀ hvS, Nat.cast_zero]; positivity
  · intro u v hadj; rcases (edgeDiff_induceSpan_adj F₀ S_out u v).mp hadj with ⟨_, hu | hv⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  · have hedg : #(induceSpan F₀ Finset.univ).edgeFinset = #F₀.edgeFinset := by
      congr 1; ext e; induction e using Sym2.ind with | h x y => simp [mem_edgeFinset,
        induceSpan_adj]
    rwa [hedg] at hcard_out

private lemma glueOneAndRest {V : Type*} {H U_H' : SimpleGraph V}
    {t' k : ℕ} (C_rest : U_H'.EdgeLabeling (Fin t')) (hH_free : ¬ (pathGraph k ⊑ H))
    (hC_rest_free : ∀ b : Fin t', ¬ (pathGraph k ⊑ C_rest.labelGraph b)) :
    ∃ C_H : (H ⊔ U_H').EdgeLabeling (Fin (1 + t')),
      ∀ a : Fin (1 + t'), ¬ (pathGraph k ⊑ C_H.labelGraph a) := by
  classical
  let U_H := H ⊔ U_H'
  let C_one : H.EdgeLabeling (Fin 1) := EdgeLabeling.mk (fun _ _ _ ↦ 0) fun _ _ _ ↦ rfl
  let C_rest' : (edgeDiff U_H H).EdgeLabeling (Fin t') := EdgeLabeling.mk
    (fun u v h ↦ C_rest.get u v (let h' := (edgeDiff_adj U_H H u v).mp h; h'.1.resolve_left h'.2))
    (fun u v h ↦ let h' := (edgeDiff_adj U_H H u v).mp h
      C_rest.get_comm u v (h'.1.symm.resolve_left fun hp ↦ h'.2 hp.symm))
  refine ⟨glueEdgeLabeling H U_H C_one C_rest', glueEdgeLabeling_free H U_H C_one C_rest'
    (fun _ hcon ↦ hH_free (hcon.mono_right C_one.labelGraph_le)) fun b hcon ↦ hC_rest_free b ?_⟩
  refine hcon.mono_right (labelGraph_le_of_map C_rest' C_rest b b fun u v hdiff hcol ↦ ?_)
  dsimp only [C_rest'] at hcol; rw [EdgeLabeling.get_mk] at hcol
  exact ⟨((edgeDiff_adj U_H H u v).mp hdiff).1.resolve_left ((edgeDiff_adj U_H H u v).mp hdiff).2,
    hcol⟩

private lemma round_step_beta {β₀ c₀ c c' : ℝ} {r i : ℕ}
    (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < 1) (hc₀_pos : 0 < c₀) (hr200 : 2 ^ 200 ≤ r)
    (hc_pos : 0 < c) (hc_le : c ≤ c₀) (hc'_nn : 0 ≤ c')
    (hstop : 1 / ((r : ℝ) * Real.log r) ≤ β₀ * (c / c₀) ^ ((8 : ℝ) / 9))
    (hc'_le_c : c' ≤ c * (1 - 10 / ((β₀ * (c / c₀) ^ ((8 : ℝ) / 9)) ^ ((9 : ℝ) / 10) * r)))
    (hβ_inv : (β₀ * (c / c₀) ^ ((8 : ℝ) / 9)) ^ ((9 : ℝ) / 10) ≤
      β₀ ^ ((9 : ℝ) / 10) - 8 * (i : ℝ) / r) :
    (β₀ * (c' / c₀) ^ ((8 : ℝ) / 9)) ^ ((9 : ℝ) / 10) ≤
      β₀ ^ ((9 : ℝ) / 10) - 8 * ((i + 1 : ℕ) : ℝ) / r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 200) hr200
  let β := β₀ * (c / c₀) ^ ((8 : ℝ) / 9)
  have hβ_le : β ≤ β₀ := mul_le_of_le_one_right hβ₀_pos.le (Real.rpow_le_one
    (div_nonneg hc_pos.le hc₀_pos.le) ((div_le_one hc₀_pos).mpr hc_le) (by norm_num))
  let seq : ℕ → ℝ := fun j ↦ if j = 0 then c else c'
  have hci := claim_ci (mul_pos hβ₀_pos (Real.rpow_pos_of_pos (div_pos hc_pos hc₀_pos) _))
    (hβ_le.trans hβ₀_lt.le) hc_pos hr200 seq
    (fun j ↦ by dsimp [seq]; split_ifs <;> [exact hc_pos.le; exact hc'_nn])
    (by simp [seq]) fun j hj ↦ by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0; dsimp [seq]
      rw [div_self hc_pos.ne', Real.one_rpow, mul_one]
      exact ⟨hstop, hc'_le_c⟩
  have hseq1 : β * (seq 1 / c) ^ ((8 : ℝ) / 9) = β₀ * (c' / c₀) ^ ((8 : ℝ) / 9) := by
    dsimp [seq, β]
    rw [mul_assoc, ← Real.mul_rpow
      (div_nonneg hc_pos.le hc₀_pos.le) (div_nonneg hc'_nn hc_pos.le)]
    congr 2; field_simp [hc_pos.ne', hc₀_pos.ne']
  rw [hseq1] at hci
  have heq : 8 * ((i + 1 : ℕ) : ℝ) / r = 8 * (i : ℝ) / r + 8 * (1 : ℕ) / r := by push_cast; ring
  linarith

private lemma roundInduction
    {β₀ c₀ : ℝ} (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < 1) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    {R₀ : ℕ}
    (hmain : ∀ r : ℕ, R₀ ≤ r → ∀ k : ℕ, 200 * Real.log r ≤ (k : ℝ) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {β : ℝ}, 0 < β → β ≤ β₀ → (G.maxDegree : ℝ) ≤ β * r * Real.log r →
        (#G.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k →
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ ¬ (pathGraph k ⊑ H) ∧
          10 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r) ≤ (#H.edgeFinset : ℝ))
    {r k : ℕ} (hr_R₀ : R₀ ≤ r) (hr200 : 2 ^ 200 ≤ r) (hk : 200 * Real.log r ≤ (k : ℝ))
    {V : Type} [Fintype V] :
    ∀ e : ℕ, ∀ (i : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], #G.edgeFinset = e →
      let c := (#G.edgeFinset : ℝ) / ((r : ℝ) ^ 2 * Real.log r * k)
      let β := β₀ * (c / c₀) ^ ((8 : ℝ) / 9)
      c ≤ c₀ → (G.maxDegree : ℝ) ≤ β * r * Real.log r →
      β ^ ((9 : ℝ) / 10) ≤ β₀ ^ ((9 : ℝ) / 10) - 8 * (i : ℝ) / r →
      ∃ (t : ℕ) (U_H : SimpleGraph V) (_ : DecidableRel U_H.Adj) (V_del : Finset V)
        (C_H : U_H.EdgeLabeling (Fin t)), U_H ≤ G ∧ i + t ≤ r / 8 ∧
        (V_del.card : ℝ) ≤ (9 * (r : ℝ) * k * c₀ ^ ((8 : ℝ) / 9) / β₀) * c ^ ((1 : ℝ) / 9) ∧
        (∀ a : Fin t, ¬ (pathGraph k ⊑ C_H.labelGraph a)) ∧
        (∀ u v, (edgeDiff G U_H).Adj u v → u ∈ V_del ∨ v ∈ V_del) := by
  classical
  have hr_pos_nat : 0 < r := lt_of_lt_of_le (by decide : 0 < 2 ^ 200) hr200
  have hr_gt1 : 1 < r := lt_of_lt_of_le (by decide : 1 < 2 ^ 200) hr200
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos_nat
  have hlog1 : 1 ≤ Real.log r := one_le_log_of_two_pow_200 hr200
  have hlog_pos : 0 < Real.log r := by linarith
  have hk200 : 200 ≤ k := by
    have : (200 : ℝ) ≤ 200 * Real.log r := by linarith
    exact_mod_cast this.trans hk
  have hk_pos : 0 < k := by omega
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  set D : ℝ := (r : ℝ) ^ 2 * Real.log r * k; have hD_pos : 0 < D := by positivity
  intro e; induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro i G _ he c β hc_le hG_deg hβ_inv
    have hc_nn : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hD_pos.le
    have hβ_nn : 0 ≤ β := mul_nonneg hβ₀_pos.le (Real.rpow_nonneg (div_nonneg hc_nn hc₀_pos.le) _)
    by_cases hstop : β < 1 / ((r : ℝ) * Real.log r)
    · have hmax_lt1 : (G.maxDegree : ℝ) < ((1 : ℕ) : ℝ) := by
        calc (G.maxDegree : ℝ) ≤ β * r * Real.log r := hG_deg
          _ < (1 / ((r : ℝ) * Real.log r)) * r * Real.log r :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hstop hr_pos) hlog_pos
          _ = ((1 : ℕ) : ℝ) := by rw [Nat.cast_one]; field_simp [hr_pos.ne', hlog_pos.ne']
      have hmax0 : G.maxDegree = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hmax_lt1)
      have hi_le : i ≤ r / 8 := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr <| by
        have := corollary_iteration_stop hβ₀_pos hβ₀_lt hβ_nn hr_pos_nat hβ_inv
        have hmul : ((i * 8 : ℕ) : ℝ) ≤ (r : ℝ) := by push_cast; linarith
        exact_mod_cast hmul
      refine ⟨0, ⊥, inferInstance, ∅,
        EdgeLabeling.mk (fun _ _ h ↦ False.elim h) (fun _ _ h ↦ False.elim h), bot_le, hi_le,
        by simp only [Finset.card_empty, Nat.cast_zero]; positivity, fun a ↦ Fin.elim0 a,
        fun u v hadj ↦ by
          have hdu : 0 < G.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
            exact ⟨v, (G.mem_neighborFinset u v).mpr ((edgeDiff_adj G ⊥ u v).mp hadj).1⟩
          have hle := G.degree_le_maxDegree u; omega⟩
    · push Not at hstop
      have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos one_pos (mul_pos hr_pos hlog_pos)) hstop
      have hβ_le : β ≤ β₀ := mul_le_of_le_one_right hβ₀_pos.le <| Real.rpow_le_one
        (div_nonneg hc_nn hc₀_pos.le) ((div_le_one hc₀_pos).mpr hc_le) (by norm_num)
      have hG_edges : (#G.edgeFinset : ℝ) ≤ D :=
        (show (#G.edgeFinset : ℝ) = c * D by dsimp [c]; field_simp [hD_pos.ne']).trans_le
          ((mul_le_mul_of_nonneg_right (hc_le.trans hc₀_le) hD_pos.le).trans_eq (one_mul D))
      obtain ⟨H, decH, hHG, hH_free, hH_edges⟩ :=
        hmain r hr_R₀ k hk G hβ_pos hβ_le hG_deg hG_edges
      let instH : DecidableRel H.Adj := decH
      have hc_pos : 0 < c := by
        by_contra hc0; have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0) hc_nn
        have hβ0 : β = 0 := by simp [β, hc_eq]
        have h1_pos : (0 : ℝ) < 1 / ((r : ℝ) * Real.log r) := by positivity
        linarith
      have hG_edge_pos : 0 < (#G.edgeFinset : ℝ) := by
        rw [show (#G.edgeFinset : ℝ) = c * D by dsimp [c]; field_simp [hD_pos.ne']]
        exact mul_pos hc_pos hD_pos
      have hH_edge_pos : 0 < #H.edgeFinset := Nat.cast_pos.mp <| lt_of_lt_of_le
        (div_pos (mul_pos (by norm_num) hG_edge_pos)
          (mul_pos (Real.rpow_pos_of_pos hβ_pos _) hr_pos)) hH_edges
      let F₀ : SimpleGraph V := edgeDiff G H
      have hF₀_lt : #F₀.edgeFinset < e := by
        have hadd := card_edgeFinset_add_edgeDiff hHG
        change #H.edgeFinset + #F₀.edgeFinset = #G.edgeFinset at hadd; omega
      obtain ⟨G', decG', V_i, hG'F₀, hG'_deg, hG'_cov, hV_i_card⟩ :=
        peelHighDeg F₀ hβ₀_pos hc₀_pos hr_gt1 hk_pos
      let instG' : DecidableRel G'.Adj := decG'
      have hG'F₀_edges : #G'.edgeFinset ≤ #F₀.edgeFinset :=
        Finset.card_le_card (edgeFinset_mono hG'F₀)
      let c' : ℝ := (#G'.edgeFinset : ℝ) / D
      have hc'_le_c : c' ≤ c * (1 - 10 / (β ^ ((9 : ℝ) / 10) * r)) := by
        have hadd : (#H.edgeFinset : ℝ) + (#F₀.edgeFinset : ℝ) = (#G.edgeFinset : ℝ) := by
          exact_mod_cast card_edgeFinset_add_edgeDiff hHG
        have hG'_le_sub : (#G'.edgeFinset : ℝ) ≤
            (#G.edgeFinset : ℝ) * (1 - 10 / (β ^ ((9 : ℝ) / 10) * r)) := by
          have h1 : (#G'.edgeFinset : ℝ) ≤ (#F₀.edgeFinset : ℝ) := by exact_mod_cast hG'F₀_edges
          linarith [show (#G.edgeFinset : ℝ) * (1 - 10 / (β ^ ((9 : ℝ) / 10) * r)) =
              (#G.edgeFinset : ℝ) - 10 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r) by ring]
        exact (div_le_div_of_nonneg_right hG'_le_sub hD_pos.le).trans_eq (by dsimp [c]; ring)
      have hc'_le : c' ≤ c₀ :=
        hc'_le_c.trans ((mul_le_of_le_one_right hc_nn (sub_le_self 1 (by positivity))).trans hc_le)
      have hG'_deg' : (G'.maxDegree : ℝ) ≤ β₀ * (c' / c₀) ^ ((8 : ℝ) / 9) * r * Real.log r :=
        (show (#G'.edgeFinset : ℝ) / (c₀ * (r : ℝ) ^ 2 * Real.log r * k) = c' / c₀ by
          dsimp [c', D]; rw [div_div]; congr 1; ring) ▸ hG'_deg
      obtain ⟨t', U_H', decU_H', V_rem, C_rest, hU_H'G', hit'_le, hV_rem_card, hC_rest_free,
          hU_H'_cov⟩ := ih #G'.edgeFinset (lt_of_le_of_lt hG'F₀_edges hF₀_lt) (i + 1)
          G' rfl hc'_le hG'_deg' (round_step_beta hβ₀_pos hβ₀_lt hc₀_pos hr200 hc_pos hc_le
            (div_nonneg (Nat.cast_nonneg _) hD_pos.le) hstop hc'_le_c hβ_inv)
      let instU_H' : DecidableRel U_H'.Adj := decU_H'
      have hV_del_card : ((V_i ∪ V_rem).card : ℝ) ≤
          (9 * (r : ℝ) * k * c₀ ^ ((8 : ℝ) / 9) / β₀) * c ^ ((1 : ℝ) / 9) := by
        have hle_diff : (#(edgeDiff G H).edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_mono (edgeDiff_le G H)))
        have hΦ_mono := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hD_pos.le)
          (div_le_div_of_nonneg_right hle_diff hD_pos.le) (by norm_num : (0 : ℝ) ≤ 1 / 9)
        have hVi_le := hV_i_card.trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hΦ_mono _) (by positivity))
        exact (by exact_mod_cast Finset.card_union_le V_i V_rem :
          ((V_i ∪ V_rem).card : ℝ) ≤ (V_i.card : ℝ) + (V_rem.card : ℝ)).trans
          ((add_le_add hVi_le hV_rem_card).trans_eq (by ring))
      obtain ⟨C_H, hC_H_free⟩ := glueOneAndRest C_rest hH_free hC_rest_free
      exact ⟨1 + t', H ⊔ U_H', inferInstance, V_i ∪ V_rem, C_H,
        sup_le hHG (hU_H'G'.trans (hG'F₀.trans (edgeDiff_le G H))), by omega, hV_del_card,
        hC_H_free, fun u v hadj ↦ by
          obtain ⟨hGuv, hnUH⟩ := (edgeDiff_adj G (H ⊔ U_H') u v).mp hadj
          by_cases hG'uv : G'.Adj u v
          · exact (hU_H'_cov u v ((edgeDiff_adj G' U_H' u v).mpr
              ⟨hG'uv, fun hp ↦ hnUH (Or.inr hp)⟩)).elim
              (Or.inl ∘ Finset.mem_union_right _) (Or.inr ∘ Finset.mem_union_right _)
          · exact (hG'_cov u v ((edgeDiff_adj F₀ G' u v).mpr
              ⟨(edgeDiff_adj G H u v).mpr ⟨hGuv, fun hp ↦ hnUH (Or.inl hp)⟩, hG'uv⟩)).elim
              (Or.inl ∘ Finset.mem_union_left _) (Or.inr ∘ Finset.mem_union_left _)⟩

private lemma colorRemainder {V : Type*}
    (R : SimpleGraph V) (C : Finset V) (hcov : ∀ u v, R.Adj u v → u ∈ C ∨ v ∈ C)
    {r k : ℕ} (hr : 2 ^ 200 ≤ r) (hk : 200 ≤ k)
    (hC_card : (C.card : ℝ) ≤ (r : ℝ) * (k : ℝ) / 10) :
    ∃ C_R : R.EdgeLabeling (Fin (r / 4)),
      ∀ b : Fin (r / 4), ¬ (pathGraph k ⊑ C_R.labelGraph b) := by
  classical
  let s : ℕ := r / 4; let m : ℕ := k / 2 - 2; have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_lt : (m : ℝ) < (k : ℝ) / 2 - 1 := by
    have h1 : ((k / 2 : ℕ) : ℝ) * 2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
    have hcast : (m : ℝ) = ((k / 2 : ℕ) : ℝ) - 2 := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 2 ≤ k / 2)]; norm_num
    linarith
  have hC_le_sm : C.card ≤ s * m := by
    have hs_ge : (9 / 40 : ℝ) * (r : ℝ) ≤ (s : ℝ) := by
      have hr4 : (r : ℝ) ≤ 4 * (s : ℝ) + 3 := by
        exact_mod_cast (by dsimp [s]; omega : r ≤ 4 * s + 3)
      have hr1000 : (1000 : ℝ) ≤ r := by exact_mod_cast le_trans (by decide : 1000 ≤ 2 ^ 200) hr
      linarith
    have hm_ge : (9 / 20 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by
      have hk2 : (k : ℝ) ≤ 2 * (m : ℝ) + 5 := by
        exact_mod_cast (by dsimp [m]; omega : k ≤ 2 * m + 5)
      have hk200_r : (200 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hnn : 0 ≤ (r : ℝ) * (k : ℝ) := mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg k)
    exact Nat.cast_le.mp <| hC_card.trans <| (show (r : ℝ) * (k : ℝ) / 10 ≤
      ((9 / 40 : ℝ) * (r : ℝ)) * ((9 / 20 : ℝ) * (k : ℝ)) by nlinarith).trans
      ((mul_le_mul hs_ge hm_ge (by positivity) (by positivity)).trans_eq (by push_cast; rfl))
  let e := Finset.equivFin C
  let bucket : ∀ {v : V}, v ∈ C → Fin s := fun {v} hv ↦ ⟨(e ⟨v, hv⟩).val / m,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le (e ⟨v, hv⟩).isLt (mul_comm s m ▸ hC_le_sm))⟩
  let colorFn : ∀ u v : V, R.Adj u v → Fin s := fun u v hadj ↦
    if hu : u ∈ C then if hv : v ∈ C then min (bucket hu) (bucket hv) else bucket hu
    else bucket ((hcov u v hadj).resolve_left hu)
  let C_R : R.EdgeLabeling (Fin s) := EdgeLabeling.mk colorFn fun u v h ↦ by
    dsimp [colorFn]; by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · simp only [hu, hv, ↓reduceDIte]; exact min_comm _ _
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · exact absurd (hcov u v h) (not_or.mpr ⟨hu, hv⟩)
  refine ⟨C_R, fun b ↦ ?_⟩
  let S_b : Finset V := C.filter fun v ↦ ∃ hv : v ∈ C, bucket hv = b
  have hSb_cov : ∀ u v, (C_R.labelGraph b).Adj u v → u ∈ S_b ∨ v ∈ S_b := fun u v hadj ↦ by
    obtain ⟨hR, hcol⟩ := (EdgeLabeling.labelGraph_adj u v).mp hadj
    rw [← EdgeLabeling.get_eq C_R u v hR] at hcol
    dsimp only [C_R] at hcol; rw [EdgeLabeling.get_mk] at hcol; dsimp only [colorFn] at hcol
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · simp only [hu, hv, ↓reduceDIte] at hcol
        rcases min_eq_iff.mp hcol with ⟨hb1, _⟩ | ⟨hb2, _⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hu, hu, hb1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hv, hv, hb2⟩)
      · simp only [hu, hv, ↓reduceDIte] at hcol; exact Or.inl (Finset.mem_filter.mpr ⟨hu, hu, hcol⟩)
    · have hv : v ∈ C := (hcov u v hR).resolve_left hu
      simp only [hu, ↓reduceDIte] at hcol; exact Or.inr (Finset.mem_filter.mpr ⟨hv, hv, hcol⟩)
  have hSb_card : S_b.card ≤ m := by
    let φ : S_b → Fin m := fun ⟨v, hv⟩ ↦
      ⟨(e ⟨v, (Finset.mem_filter.mp hv).1⟩).val % m, Nat.mod_lt _ hm_pos⟩
    have hφ : Function.Injective φ := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ by
      obtain ⟨hv₁C, _, hb₁⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂C, _, hb₂⟩ := Finset.mem_filter.mp hv₂
      have hb₁' : (e ⟨v₁, hv₁C⟩).val / m = b.val := congrArg Fin.val hb₁
      have hb₂' : (e ⟨v₂, hv₂C⟩).val / m = b.val := congrArg Fin.val hb₂
      have hmod : (e ⟨v₁, hv₁C⟩).val % m = (e ⟨v₂, hv₂C⟩).val % m := congrArg Fin.val heq
      have hval : (e ⟨v₁, hv₁C⟩).val = (e ⟨v₂, hv₂C⟩).val := by
        rw [← Nat.div_add_mod (e ⟨v₁, hv₁C⟩).val m, ← Nat.div_add_mod (e ⟨v₂, hv₂C⟩).val m,
          hb₁', hb₂', hmod]
      exact Subtype.ext (congrArg (Subtype.val : C → V) (e.injective (Fin.ext hval)))
    have hcard := Fintype.card_le_of_injective φ hφ
    rwa [Fintype.card_coe, Fintype.card_fin] at hcard
  exact not_pathGraph_isContained_of_edgeCover_card_lt_real hSb_cov
    ((Nat.cast_le.mpr hSb_card).trans_lt hm_lt)

-- Source correspondence: `sec:main-pf` colouring construction (`main.tex:521-622`)
/-- Colouring construction from `sec:main-pf` (`main.tex:521-622`): there exist `c₀ > 0` and
`R_big ≥ 2^200` such that for all `r ≥ R_big`, `k ≥ 200 log r`, and every finite graph `F` on `Type`
with `#F.edgeFinset ≤ c₀ r^2 (log r) k`, there exists a `P_k`-free `r`-edge-colouring of `F`. -/
theorem exists_edgeLabeling_no_pathGraph_of_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ R_big : ℕ, 2 ^ 200 ≤ R_big ∧
      ∀ {r k : ℕ}, R_big ≤ r → 200 * Real.log r ≤ (k : ℝ) →
        ∀ {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj],
          (#F.edgeFinset : ℝ) ≤ c₀ * (r : ℝ) ^ 2 * Real.log r * (k : ℝ) →
          ∃ C : F.EdgeLabeling (Fin r), ∀ c : Fin r, ¬ (pathGraph k ⊑ C.labelGraph c) := by
  classical
  obtain ⟨β₀, hβ₀_pos, hβ₀_lt, R₀, _, hmain⟩ := lemma_main_le.{0}
  let c₀ : ℝ := β₀ / 90
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_le1 : c₀ ≤ 1 := by dsimp [c₀]; linarith
  refine ⟨c₀, hc₀_pos, max R₀ (2 ^ 200), le_max_right _ _,
    fun {r k} hr_big hk V _ F _ hF_edges ↦ ?_⟩
  have hr200 : 2 ^ 200 ≤ r := (le_max_right _ _).trans hr_big
  have hr_gt1 : 1 < r := lt_of_lt_of_le (by decide : 1 < 2 ^ 200) hr200
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlog1 : 1 ≤ Real.log r := one_le_log_of_two_pow_200 hr200
  have hlog_pos : 0 < Real.log r := by linarith
  have hk200 : 200 ≤ k := by
    have : (200 : ℝ) ≤ 200 * Real.log r := by linarith
    exact_mod_cast this.trans hk
  have hk_pos : 0 < k := by omega
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  obtain ⟨G₀, decG₀, V_neg, hG₀F, hG₀_deg, hG₀_cov, hV_neg_card⟩ :=
    peelHighDeg F hβ₀_pos hc₀_pos hr_gt1 hk_pos
  let instG₀ : DecidableRel G₀.Adj := decG₀
  set D : ℝ := (r : ℝ) ^ 2 * Real.log r * (k : ℝ)
  have hD_pos : 0 < D := by positivity
  have hF_edges_D : (#F.edgeFinset : ℝ) ≤ c₀ * D := hF_edges.trans_eq (by dsimp [D]; ring)
  have hcG₀_le : (#G₀.edgeFinset : ℝ) / D ≤ c₀ := (div_le_iff₀ hD_pos).mpr
    ((Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_mono hG₀F))).trans hF_edges_D)
  have hG₀_deg' : (G₀.maxDegree : ℝ) ≤
      (β₀ * ((#G₀.edgeFinset : ℝ) / D / c₀) ^ ((8 : ℝ) / 9)) * r * Real.log r :=
    (show (#G₀.edgeFinset : ℝ) / (c₀ * (r : ℝ) ^ 2 * Real.log r * k) =
      (#G₀.edgeFinset : ℝ) / D / c₀ by dsimp [D]; rw [div_div]; congr 1; ring) ▸ hG₀_deg
  have hβG₀_inv : (β₀ * ((#G₀.edgeFinset : ℝ) / D / c₀) ^ ((8 : ℝ) / 9)) ^ ((9 : ℝ) / 10) ≤
      β₀ ^ ((9 : ℝ) / 10) - 8 * ((0 : ℕ) : ℝ) / r := by
    have hnn : 0 ≤ (#G₀.edgeFinset : ℝ) / D / c₀ := by positivity
    rw [Nat.cast_zero, mul_zero, zero_div, sub_zero]
    exact Real.rpow_le_rpow (mul_nonneg hβ₀_pos.le (Real.rpow_nonneg hnn _))
      (mul_le_of_le_one_right hβ₀_pos.le
        (Real.rpow_le_one hnn ((div_le_one hc₀_pos).mpr hcG₀_le) (by norm_num))) (by norm_num)
  obtain ⟨t, U_H, decU_H, V_del, C_H, _, ht_le, hV_del_card, hC_H_free, hU_H_cov⟩ :=
    roundInduction hβ₀_pos hβ₀_lt hc₀_pos hc₀_le1 hmain ((le_max_left _ _).trans hr_big)
      hr200 hk #G₀.edgeFinset 0 G₀ rfl hcG₀_le hG₀_deg' hβG₀_inv
  let instU_H : DecidableRel U_H.Adj := decU_H
  let C : Finset V := V_neg ∪ V_del
  let R : SimpleGraph V := edgeDiff F U_H
  have hR_cov : ∀ u v, R.Adj u v → u ∈ C ∨ v ∈ C := fun u v hadj ↦ by
    obtain ⟨hFuv, hnUH⟩ := (edgeDiff_adj F U_H u v).mp hadj
    by_cases hG₀uv : G₀.Adj u v
    · exact (hU_H_cov u v ((edgeDiff_adj G₀ U_H u v).mpr ⟨hG₀uv, hnUH⟩)).elim
        (Or.inl ∘ Finset.mem_union_right _) (Or.inr ∘ Finset.mem_union_right _)
    · exact (hG₀_cov u v ((edgeDiff_adj F G₀ u v).mpr ⟨hFuv, hG₀uv⟩)).elim
        (Or.inl ∘ Finset.mem_union_left _) (Or.inr ∘ Finset.mem_union_left _)
  have hC_card : (C.card : ℝ) ≤ (r : ℝ) * (k : ℝ) / 10 := by
    have hpow_le := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hD_pos.le)
      ((div_le_iff₀ hD_pos).mpr hF_edges_D) (by norm_num : (0 : ℝ) ≤ 1 / 9)
    have hsplit : c₀ ^ ((8 : ℝ) / 9) * c₀ ^ ((1 : ℝ) / 9) = c₀ := by
      rw [← Real.rpow_add hc₀_pos]; norm_num
    have hΦ_F : (9 * (r : ℝ) * k * c₀ ^ ((8 : ℝ) / 9) / β₀) *
        ((#F.edgeFinset : ℝ) / D) ^ ((1 : ℝ) / 9) ≤ (r : ℝ) * (k : ℝ) / 10 :=
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq <| by
        rw [show 9 * (r : ℝ) * k * c₀ ^ ((8 : ℝ) / 9) / β₀ * c₀ ^ ((1 : ℝ) / 9) =
            9 * (r : ℝ) * k * (c₀ ^ ((8 : ℝ) / 9) * c₀ ^ ((1 : ℝ) / 9)) / β₀ by ring, hsplit]
        dsimp [c₀]; field_simp [hβ₀_pos.ne']; ring
    exact (by exact_mod_cast Finset.card_union_le V_neg V_del :
        (C.card : ℝ) ≤ (V_neg.card : ℝ) + (V_del.card : ℝ)).trans
      (((add_le_add hV_neg_card hV_del_card).trans_eq (by dsimp [D]; ring)).trans hΦ_F)
  obtain ⟨C_R, hC_R_free⟩ := colorRemainder R C hR_cov hr200 hk200 hC_card
  have htot_le : t + r / 4 ≤ r := by omega
  exact ⟨(glueEdgeLabeling U_H F C_H C_R).compRight (Fin.castLE htot_le),
    compRight_castLE_free (by omega) htot_le _
      (glueEdgeLabeling_free U_H F C_H C_R hC_H_free hC_R_free)⟩

end

end Papers.arxiv_2511_16656
