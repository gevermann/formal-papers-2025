module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09087.Routing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample for Disconnected Minimum Circulation in 1c-TRP (Remark `L680--682`)

Formalizes Remark `L680--682` of Section 5 of `arXiv:2503.09087v1` (*Shortest Circuits in Homology
Classes of Graphs*, Ye Luo): a concrete `4`-cycle instance where the unique `L^1`-norm minimizer
`β ∈ Λ_{\hat{G}}(α) ∩ H_1(\hat{G}, ℤ)` is disconnected, causing Algorithm 3 to output a suboptimal
walk of length `24` (`2 * 10 + 4`) whereas a connected `4`-cycle walk achieves length `22`.

## Main declarations

- `exTrpGraph`, `exTrpMetric`, `exTrpTask`: weighted `4`-cycle 1c-TRP instance.
- `exTrpMinBeta`, `exTrpMinBeta_unique_min`, `exTrpMinBeta_not_isConnected`:
  unique `L^1`-norm minimizer `β_min` is disconnected.
- `exTrp_algorithm3_not_optimal`: Algorithm 3 outputs length `24 > 22` and is not optimal.

## Source correspondence

- `DCC-arxiv.tex`, Section 5, Remark (`L680--682`).
-/

public section

namespace Papers.arxiv_2503_09087

open Set
open scoped BigOperators Graph

/-! ### Counterexample for Remark `L680--682` (Disconnected `β` Need Not Be Optimal) -/

section DisconnectedRemark

/-- Four-cycle graph `0 - 1 - 2 - 3 - 0` on `Fin 4` with edge `i` linking `i` and `i + 1`. -/
@[expose] def exTrpGraph : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3, h4]
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] theorem exTrpGraph_vertexSet : V(exTrpGraph) = Set.univ := rfl
@[simp] theorem exTrpGraph_edgeSet : E(exTrpGraph) = Set.univ := rfl
@[simp] theorem exTrpGraph_isLink (e x y : Fin 4) :
    exTrpGraph.IsLink e x y ↔ (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e) := Iff.rfl

instance instSimpleExTrpGraph : exTrpGraph.Simple where
  not_isLoopAt e x h := by
    rw [← Graph.isLink_self_iff, exTrpGraph_isLink] at h
    fin_cases e <;> fin_cases x <;> simp_all
  eq_of_isLink e f x y h1 h2 := by
    rw [exTrpGraph_isLink] at h1 h2
    fin_cases e <;> fin_cases f <;> fin_cases x <;> fin_cases y <;> simp_all

theorem exTrpGraph_connected : exTrpGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  have hs : ∀ i : Fin 4, exTrpGraph.Reachable i (i + 1) :=
    fun i ↦ ((exTrpGraph_isLink i i (i + 1)).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
  have h0 : ∀ x : Fin 4, exTrpGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Graph.Reachable.refl trivial
    · exact hs 0
    · exact (hs 0).trans (hs 1)
    · exact (hs 3).symm
  exact ⟨⟨0, trivial⟩, fun x y _ _ ↦ (h0 x).symm.trans (h0 y)⟩

theorem exTrpGraph_noIsolated : NoIsolatedVertices exTrpGraph :=
  (noIsolatedVertices_def exTrpGraph).mpr fun v _ ↦
    ⟨v, (exTrpGraph.mem_incidenceSet v v).mpr ⟨v + 1, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- Edge metric on `exTrpGraph`: `μ(0,1) = μ(2,3) = 1`, `μ(1,2) = μ(3,0) = 10`. -/
def exTrpMetric : Fin 4 → ℝ | 0 => 1 | 1 => 10 | 2 => 1 | 3 => 10

theorem exTrpMetric_isMetric : IsMetric exTrpGraph exTrpMetric :=
  (isMetric_def exTrpGraph exTrpMetric).mpr fun e _ ↦ by fin_cases e <;> norm_num [exTrpMetric]

/-- Task matrix `Q` with `Q 0 1 = 1`, `Q 2 3 = 1`, and `0` elsewhere (`L680--682`). -/
def exTrpTask : Fin 4 → Fin 4 → ℕ | 0, 1 => 1 | 2, 3 => 1 | _, _ => 0

theorem exTrpTask_isTaskMatrix : IsTaskMatrix exTrpGraph exTrpTask :=
  (isTaskMatrix_def exTrpGraph exTrpTask).mpr fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp [exTrpTask] at h
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩

theorem exTrpTask_ne_zero : ∃ u v, 0 < exTrpTask u v := ⟨0, 1, by decide⟩

/-- Canonical vertex coercion `Fin 4 → V(exTrpGraph)`. -/
@[expose] def exTrpVert (i : Fin 4) : exTrpGraph.toSerreGraph.V := ⟨i, trivial⟩

private noncomputable def exTrpFwdDart (k : Fin 4) : (doubledGraph exTrpGraph).toSerreGraph.E :=
  (doubledLiftArrow exTrpGraph (exTrpGraph.toSerreGraphArrow ⟨k, trivial⟩
    (exTrpVert k) (exTrpVert (k + 1)) (Or.inl ⟨rfl, rfl⟩))).1

private noncomputable def exTrpBwdDart (k : Fin 4) : (doubledGraph exTrpGraph).toSerreGraph.E :=
  (doubledLiftArrow exTrpGraph (exTrpGraph.toSerreGraphArrow ⟨k, trivial⟩
    (exTrpVert (k + 1)) (exTrpVert k) (Or.inr ⟨rfl, rfl⟩))).1

private theorem exTrpFwdDart_mem (k : Fin 4) : exTrpFwdDart k ∈ doubledOrient exTrpGraph :=
  doubledLiftArrow_mem_doubledOrient exTrpGraph _
private theorem exTrpBwdDart_mem (k : Fin 4) : exTrpBwdDart k ∈ doubledOrient exTrpGraph :=
  doubledLiftArrow_mem_doubledOrient exTrpGraph _
private theorem exTrpFwdDart_src (k : Fin 4) :
    (doubledGraph exTrpGraph).toSerreGraph.src (exTrpFwdDart k) =
      doubledVert exTrpGraph (exTrpVert k) := (doubledLiftArrow exTrpGraph _).2.1
private theorem exTrpFwdDart_tgt (k : Fin 4) :
    (doubledGraph exTrpGraph).toSerreGraph.tgt (exTrpFwdDart k) =
      doubledVert exTrpGraph (exTrpVert (k + 1)) := (doubledLiftArrow exTrpGraph _).2.2
private theorem exTrpBwdDart_src (k : Fin 4) :
    (doubledGraph exTrpGraph).toSerreGraph.src (exTrpBwdDart k) =
      doubledVert exTrpGraph (exTrpVert (k + 1)) := (doubledLiftArrow exTrpGraph _).2.1
private theorem exTrpBwdDart_tgt (k : Fin 4) :
    (doubledGraph exTrpGraph).toSerreGraph.tgt (exTrpBwdDart k) =
      doubledVert exTrpGraph (exTrpVert k) := (doubledLiftArrow exTrpGraph _).2.2
private theorem exTrpFwdDart_edge (k : Fin 4) : (exTrpFwdDart k).1.1.1 = k := by
  rw [exTrpFwdDart, doubledLiftArrow_edge]
  exact congrArg Subtype.val (exTrpGraph.toSerreGraphArrow_edge _ _ _ _)
private theorem exTrpBwdDart_edge (k : Fin 4) : (exTrpBwdDart k).1.1.1 = k := by
  rw [exTrpBwdDart, doubledLiftArrow_edge]
  exact congrArg Subtype.val (exTrpGraph.toSerreGraphArrow_edge _ _ _ _)

private theorem exTrp_dart_cases (d : (doubledGraph exTrpGraph).toSerreGraph.E)
    (hd : d ∈ doubledOrient exTrpGraph) :
    d = exTrpFwdDart d.1.1.1 ∨ d = exTrpBwdDart d.1.1.1 := by
  have hl : exTrpGraph.IsLink d.1.1.1 ((doubledGraph exTrpGraph).toSerreGraph.src d).1
      ((doubledGraph exTrpGraph).toSerreGraph.tgt d).1 :=
    ((doubledGraph exTrpGraph).toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩)
  rcases (exTrpGraph_isLink _ _ _).mp hl with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inl (doubledOrient_unique_of_endpoints exTrpGraph hd (exTrpFwdDart_mem _)
      ((Subtype.ext hs).trans (exTrpFwdDart_src _).symm)
      ((Subtype.ext ht).trans (exTrpFwdDart_tgt _).symm))
  · exact Or.inr (doubledOrient_unique_of_endpoints exTrpGraph hd (exTrpBwdDart_mem _)
      ((Subtype.ext hs).trans (exTrpBwdDart_src _).symm)
      ((Subtype.ext ht).trans (exTrpBwdDart_tgt _).symm))

private theorem exTrp_doubledVert_val (k : Fin 4) :
    (doubledVert exTrpGraph (exTrpVert k)).1 = k := rfl

private theorem exTrpFwd_ne_Bwd (j k : Fin 4) : exTrpFwdDart j ≠ exTrpBwdDart k := fun h ↦ by
  have hs := congrArg (fun d ↦ ((doubledGraph exTrpGraph).toSerreGraph.src d).1) h
  have ht := congrArg (fun d ↦ ((doubledGraph exTrpGraph).toSerreGraph.tgt d).1) h
  rw [exTrpFwdDart_src, exTrpBwdDart_src, exTrp_doubledVert_val, exTrp_doubledVert_val] at hs
  rw [exTrpFwdDart_tgt, exTrpBwdDart_tgt, exTrp_doubledVert_val, exTrp_doubledVert_val] at ht
  fin_cases j <;> fin_cases k <;> (try exact absurd hs (by decide)) <;> exact absurd ht (by decide)

private theorem exTrpFwd_inj {j k : Fin 4} (h : exTrpFwdDart j = exTrpFwdDart k) : j = k := by
  simpa [exTrpFwdDart_edge] using congrArg (fun d ↦ d.1.1.1) h

private theorem exTrpBwd_inj {j k : Fin 4} (h : exTrpBwdDart j = exTrpBwdDart k) : j = k := by
  simpa [exTrpBwdDart_edge] using congrArg (fun d ↦ d.1.1.1) h

private noncomputable def exTrpOrientFun : Fin 4 ⊕ Fin 4 → doubledOrient exTrpGraph
  | .inl k => ⟨exTrpFwdDart k, exTrpFwdDart_mem k⟩
  | .inr k => ⟨exTrpBwdDart k, exTrpBwdDart_mem k⟩

private noncomputable def exTrpOrientEquiv : Fin 4 ⊕ Fin 4 ≃ doubledOrient exTrpGraph :=
  Equiv.ofBijective exTrpOrientFun
    ⟨by rintro (j | j) (k | k) h <;> simp only [exTrpOrientFun, Subtype.mk.injEq] at h
        · exact congrArg Sum.inl (exTrpFwd_inj h)
        · exact absurd h (exTrpFwd_ne_Bwd j k)
        · exact absurd h.symm (exTrpFwd_ne_Bwd k j)
        · exact congrArg Sum.inr (exTrpBwd_inj h),
     by rintro ⟨d, hd⟩; rcases exTrp_dart_cases d hd with h | h
        · exact ⟨Sum.inl d.1.1.1, Subtype.ext h.symm⟩
        · exact ⟨Sum.inr d.1.1.1, Subtype.ext h.symm⟩⟩

private theorem exTrpOrientEquiv_inl (k : Fin 4) :
    (exTrpOrientEquiv (.inl k)).1 = exTrpFwdDart k := rfl
private theorem exTrpOrientEquiv_inr (k : Fin 4) :
    (exTrpOrientEquiv (.inr k)).1 = exTrpBwdDart k := rfl

private theorem exTrp_l1Norm_formula (γ : Chain1 (doubledGraph exTrpGraph)) :
    l1Norm (doubledGraph exTrpGraph) (doubledMetric exTrpMetric) γ =
      (|(dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 0) : ℝ)| +
       |(dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 0) : ℝ)|) * 1 +
      (|(dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 1) : ℝ)| +
       |(dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 1) : ℝ)|) * 10 +
      (|(dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 2) : ℝ)| +
       |(dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 2) : ℝ)|) * 1 +
      (|(dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 3) : ℝ)| +
       |(dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 3) : ℝ)|) * 10 := by
  classical
  let hO := doubledOrient_isOrientation exTrpGraph
  let e1 := orientToCanon (doubledGraph exTrpGraph) (doubledOrient exTrpGraph) hO
  let _ : Fintype (canonOrient (doubledGraph exTrpGraph)) :=
    Fintype.ofEquiv (Fin 4 ⊕ Fin 4) (exTrpOrientEquiv.trans e1)
  let _ : Fintype (doubledOrient exTrpGraph) := Fintype.ofEquiv (Fin 4 ⊕ Fin 4) exTrpOrientEquiv
  rw [l1Norm_def, Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
    rw [Finsupp.notMem_support_iff.mp he]; simp]
  simp only [doubledMetric_apply]
  rw [← Fintype.sum_equiv e1 (fun d ↦ |(dartDeg (doubledGraph exTrpGraph) γ d.1 : ℝ)| *
      exTrpMetric d.1.1.1.1) (fun e ↦ |(γ e : ℝ)| * exTrpMetric e.1.1.1.1) fun d ↦ ?_]
  · rw [← Fintype.sum_equiv exTrpOrientEquiv _ _ fun _ ↦ rfl,
      Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [exTrpOrientEquiv_inl, exTrpOrientEquiv_inr, exTrpFwdDart_edge, exTrpBwdDart_edge,
      exTrpMetric]; ring
  · have hsym := congrArg Subtype.val (e1.symm_apply_apply d)
    by_cases hmem : (e1 d).1 ∈ doubledOrient exTrpGraph
    · rw [orientToCanon_symm_val_of_mem _ hO hmem] at hsym; rw [← hsym, dartDeg_pos]
    · rw [orientToCanon_symm_val_of_notMem _ hO hmem] at hsym
      rw [← hsym, dartDeg_rev, dartDeg_pos, Int.cast_neg, abs_neg]; simp

private theorem exTrp_vertexDeg_formula (γ : Chain1 (doubledGraph exTrpGraph)) (i : Fin 4) :
    vertexDeg (doubledGraph exTrpGraph) γ (doubledVert exTrpGraph (exTrpVert i)) =
      (dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart i) -
       dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart i)) -
      (dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart (i - 1)) -
       dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart (i - 1))) := by
  classical
  let hO := doubledOrient_isOrientation exTrpGraph
  let _ : Fintype (doubledOrient exTrpGraph) := Fintype.ofEquiv (Fin 4 ⊕ Fin 4) exTrpOrientEquiv
  have hout : orientOutDeg (doubledGraph exTrpGraph) (doubledOrient exTrpGraph) hO γ
      (doubledVert exTrpGraph (exTrpVert i)) =
      ∑ d : doubledOrient exTrpGraph,
        if (doubledGraph exTrpGraph).toSerreGraph.src d.1 =
          doubledVert exTrpGraph (exTrpVert i) then
          dartDeg (doubledGraph exTrpGraph) γ d.1 else 0 := by
    rw [orientOutDeg_def, Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ by
      rw [Finsupp.notMem_support_iff.mp hd]; simp]
    simp_rw [chainEquivOrient_apply]
  have hin : orientInDeg (doubledGraph exTrpGraph) (doubledOrient exTrpGraph) hO γ
      (doubledVert exTrpGraph (exTrpVert i)) =
      ∑ d : doubledOrient exTrpGraph,
        if (doubledGraph exTrpGraph).toSerreGraph.tgt d.1 =
          doubledVert exTrpGraph (exTrpVert i) then
          dartDeg (doubledGraph exTrpGraph) γ d.1 else 0 := by
    rw [orientInDeg_def, Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ by
      rw [Finsupp.notMem_support_iff.mp hd]; simp]
    simp_rw [chainEquivOrient_apply]
  rw [vertexDeg_eq_orientOutDeg_sub_orientInDeg _ _ hO, hout, hin,
    ← Fintype.sum_equiv exTrpOrientEquiv _ _ fun _ ↦ rfl,
    ← Fintype.sum_equiv exTrpOrientEquiv _ _ fun _ ↦ rfl,
    Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  have hinj : ∀ a b : Fin 4,
      (doubledVert exTrpGraph (exTrpVert a) = doubledVert exTrpGraph (exTrpVert b)) ↔ a = b :=
    fun _ _ ↦ ⟨fun h ↦ congrArg Subtype.val h,
      congrArg (fun k ↦ doubledVert exTrpGraph (exTrpVert k))⟩
  simp only [exTrpOrientEquiv_inl, exTrpOrientEquiv_inr, exTrpFwdDart_src, exTrpFwdDart_tgt,
    exTrpBwdDart_src, exTrpBwdDart_tgt, hinj]
  fin_cases i <;> simp [show (-1 : Fin 4) = 3 by decide] <;> ring

/-- Disconnected minimum-`L^1`-norm circulation `β_min` closing `0 ↔ 1` and `2 ↔ 3` (`L680`). -/
noncomputable def exTrpMinBeta : Chain1 (doubledGraph exTrpGraph) :=
  dartChain (doubledGraph exTrpGraph) (exTrpFwdDart 0) +
  dartChain (doubledGraph exTrpGraph) (exTrpBwdDart 0) +
  dartChain (doubledGraph exTrpGraph) (exTrpFwdDart 2) +
  dartChain (doubledGraph exTrpGraph) (exTrpBwdDart 2)

private theorem exTrp_dartDeg_single {d₁ d₂ : (doubledGraph exTrpGraph).toSerreGraph.E}
    (h₁ : d₁ ∈ doubledOrient exTrpGraph) (h₂ : d₂ ∈ doubledOrient exTrpGraph) :
    dartDeg (doubledGraph exTrpGraph) (dartChain (doubledGraph exTrpGraph) d₁) d₂ =
      @ite ℤ (d₂ = d₁) (Classical.propDecidable _) 1 0 := by
  by_cases h : d₂ = d₁
  · subst h; rw [dartDeg_dartChain_self]; simp
  · have hr : d₂ ≠ (doubledGraph exTrpGraph).toSerreGraph.rev d₁ := fun hr ↦
      TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ (doubledOrient_isOrientation exTrpGraph)
        d₁ h₁ (hr ▸ h₂)
    rw [dartDeg_dartChain_of_ne _ h hr]; simp [h]

private theorem exTrpMinBeta_dartDeg_of_mem {d : (doubledGraph exTrpGraph).toSerreGraph.E}
    (hd : d ∈ doubledOrient exTrpGraph) :
    dartDeg (doubledGraph exTrpGraph) exTrpMinBeta d =
      if d.1.1.1 = 0 ∨ d.1.1.1 = 2 then 1 else 0 := by
  have hfi : ∀ j k, (exTrpFwdDart j = exTrpFwdDart k) ↔ j = k :=
    fun _ _ ↦ ⟨exTrpFwd_inj, congrArg _⟩
  have hbi : ∀ j k, (exTrpBwdDart j = exTrpBwdDart k) ↔ j = k :=
    fun _ _ ↦ ⟨exTrpBwd_inj, congrArg _⟩
  have hnb : ∀ j k, exTrpBwdDart j ≠ exTrpFwdDart k := fun j k ↦ (exTrpFwd_ne_Bwd k j).symm
  rw [exTrpMinBeta, dartDeg_add, dartDeg_add, dartDeg_add,
    exTrp_dartDeg_single (exTrpFwdDart_mem 0) hd, exTrp_dartDeg_single (exTrpBwdDart_mem 0) hd,
    exTrp_dartDeg_single (exTrpFwdDart_mem 2) hd, exTrp_dartDeg_single (exTrpBwdDart_mem 2) hd]
  rcases exTrp_dart_cases d hd with h | h <;> rw [h]
  · generalize d.1.1.1 = k; rw [exTrpFwdDart_edge]
    simp only [hfi, exTrpFwd_ne_Bwd]; fin_cases k <;> simp
  · generalize d.1.1.1 = k; rw [exTrpBwdDart_edge]
    simp only [hbi, hnb]; fin_cases k <;> simp

private theorem exTrpMinBeta_mem_suppEdges_iff (e : Fin 4 × Bool) :
    e ∈ suppEdges (doubledGraph exTrpGraph) exTrpMinBeta ↔ e.1 = 0 ∨ e.1 = 2 := by
  rw [mem_suppEdges_iff]
  refine ⟨fun ⟨d, hde, hpos⟩ ↦ ?_, fun hk ↦ ?_⟩
  · have hd : d ∈ doubledOrient exTrpGraph := by
      by_contra hnot
      have hr := (TauCeti.SerreGraph.IsOrientation.mem_rev_iff _
        (doubledOrient_isOrientation exTrpGraph) d).mpr hnot
      have h1 := exTrpMinBeta_dartDeg_of_mem hr; rw [dartDeg_rev] at h1; split_ifs at h1 <;> omega
    have h1 := exTrpMinBeta_dartDeg_of_mem hd; rw [hde] at h1
    split_ifs at h1 with h <;> [exact h; omega]
  · let d' : (doubledGraph exTrpGraph).toSerreGraph.E := (⟨e, ⟨trivial, trivial⟩⟩, true)
    by_cases hm : d' ∈ doubledOrient exTrpGraph
    · refine ⟨d', rfl, ?_⟩; rw [exTrpMinBeta_dartDeg_of_mem hm]; simp [d', hk]
    · have hr := (TauCeti.SerreGraph.IsOrientation.mem_rev_iff _
        (doubledOrient_isOrientation exTrpGraph) d').mpr hm
      refine ⟨(doubledGraph exTrpGraph).toSerreGraph.rev d', rfl, ?_⟩
      rw [exTrpMinBeta_dartDeg_of_mem hr]
      change 0 < if e.1 = 0 ∨ e.1 = 2 then (1 : ℤ) else 0
      simp [hk]

theorem exTrp_v0_mem_supp :
    (exTrpVert 0).1 ∈ V(suppGraph (doubledGraph exTrpGraph)
      (taskMatrixLift exTrpGraph exTrpTask)) := by
  rw [vertexSet_suppGraph, mem_ofPred_eq]
  have hp : 0 < dartDeg (doubledGraph exTrpGraph)
      (taskMatrixLift exTrpGraph exTrpTask) (exTrpFwdDart 0) := by
    rw [dartDeg_taskMatrixLift_of_mem_doubledOrient _ _ (exTrpFwdDart_mem 0),
      exTrpFwdDart_src, exTrpFwdDart_tgt]; decide
  exact ⟨(exTrpFwdDart 0).1.1, (mem_suppEdges_iff _ _ _).mpr ⟨exTrpFwdDart 0, rfl, hp⟩,
    ⟨1, by rw [doubledGraph_isLink, exTrpFwdDart_edge]; exact Or.inl ⟨rfl, rfl⟩⟩⟩

theorem exTrpMinBeta_mem :
    exTrpMinBeta ∈ trpCandidateSet exTrpGraph exTrpTask (exTrpVert 0) := by
  rw [trpCandidateSet_case1 _ _ exTrp_v0_mem_supp]
  refine ⟨(mem_chainUpperCone_iff _ _ _).mpr ((chainLe_iff_dartDeg _ _ _).mpr fun d hpos ↦ ?_),
    (mem_H1_iff _ _).mpr fun v ↦ ?_⟩
  · have hd := mem_doubledOrient_of_dartDeg_taskMatrixLift_pos exTrpGraph exTrpTask hpos
    rw [dartDeg_taskMatrixLift_of_mem_doubledOrient _ _ hd] at hpos ⊢
    rw [exTrpMinBeta_dartDeg_of_mem hd]
    rcases exTrp_dart_cases d hd with heq | heq
    · rw [heq, exTrpFwdDart_src, exTrpFwdDart_tgt, exTrp_doubledVert_val,
        exTrp_doubledVert_val] at hpos ⊢
      rw [exTrpFwdDart_edge]; generalize d.1.1.1 = k at hpos ⊢
      fin_cases k <;> simp [exTrpTask] at hpos ⊢
    · rw [heq, exTrpBwdDart_src, exTrpBwdDart_tgt, exTrp_doubledVert_val,
        exTrp_doubledVert_val] at hpos
      generalize d.1.1.1 = k at hpos; fin_cases k <;> simp [exTrpTask] at hpos
  · have hv : v = doubledVert exTrpGraph (exTrpVert v.1) := Subtype.ext rfl
    rw [hv, exTrp_vertexDeg_formula]; generalize v.1 = i
    fin_cases i <;> simp [exTrpMinBeta_dartDeg_of_mem, exTrpFwdDart_mem, exTrpBwdDart_mem,
      exTrpFwdDart_edge, exTrpBwdDart_edge]

theorem exTrpMinBeta_l1Norm :
    l1Norm (doubledGraph exTrpGraph) (doubledMetric exTrpMetric) exTrpMinBeta = 4 := by
  rw [exTrp_l1Norm_formula]
  simp [exTrpMinBeta_dartDeg_of_mem, exTrpFwdDart_mem, exTrpBwdDart_mem,
    exTrpFwdDart_edge, exTrpBwdDart_edge]
  norm_num

/-- `exTrpMinBeta` is the unique minimum-`L^1`-norm element in `Λ_{\hat{G}}(α) ∩ H_1(\hat{G}, ℤ)`,
with `‖exTrpMinBeta‖_{\hat{μ}} = 4`. -/
theorem exTrpMinBeta_unique_min {γ : Chain1 (doubledGraph exTrpGraph)}
    (hγ : γ ∈ trpCandidateSet exTrpGraph exTrpTask (exTrpVert 0)) :
    4 ≤ l1Norm (doubledGraph exTrpGraph) (doubledMetric exTrpMetric) γ ∧
      (l1Norm (doubledGraph exTrpGraph) (doubledMetric exTrpMetric) γ ≤ 4 → γ = exTrpMinBeta) := by
  rw [trpCandidateSet_case1 _ _ exTrp_v0_mem_supp] at hγ
  have hle_γ := (mem_chainUpperCone_iff _ _ _).mp hγ.1
  have h01 : 1 ≤ dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 0) := by
    have h := (chainLe_iff_dartDeg _ _ _).mp hle_γ (exTrpFwdDart 0)
      (by rw [dartDeg_taskMatrixLift_of_mem_doubledOrient _ _ (exTrpFwdDart_mem 0),
        exTrpFwdDart_src, exTrpFwdDart_tgt]; decide)
    rw [dartDeg_taskMatrixLift_of_mem_doubledOrient _ _ (exTrpFwdDart_mem 0),
      exTrpFwdDart_src, exTrpFwdDart_tgt, exTrp_doubledVert_val, exTrp_doubledVert_val] at h
    simpa [exTrpTask] using h
  have h23 : 1 ≤ dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 2) := by
    have h := (chainLe_iff_dartDeg _ _ _).mp hle_γ (exTrpFwdDart 2)
      (by rw [dartDeg_taskMatrixLift_of_mem_doubledOrient _ _ (exTrpFwdDart_mem 2),
        exTrpFwdDart_src, exTrpFwdDart_tgt]; decide)
    rw [dartDeg_taskMatrixLift_of_mem_doubledOrient _ _ (exTrpFwdDart_mem 2),
      exTrpFwdDart_src, exTrpFwdDart_tgt, exTrp_doubledVert_val, exTrp_doubledVert_val] at h
    simpa [exTrpTask] using h
  have hv1 := (mem_H1_iff _ _).mp hγ.2 (doubledVert exTrpGraph (exTrpVert 1))
  have hv2 := (mem_H1_iff _ _).mp hγ.2 (doubledVert exTrpGraph (exTrpVert 2))
  have hv3 := (mem_H1_iff _ _).mp hγ.2 (doubledVert exTrpGraph (exTrpVert 3))
  rw [exTrp_vertexDeg_formula] at hv1 hv2 hv3
  simp only [show (1 - 1 : Fin 4) = 0 by decide, show (2 - 1 : Fin 4) = 1 by decide,
    show (3 - 1 : Fin 4) = 2 by decide] at hv1 hv2 hv3
  set f0 := dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 0)
  set b0 := dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 0)
  set f1 := dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 1)
  set b1 := dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 1)
  set f2 := dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 2)
  set b2 := dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 2)
  set f3 := dartDeg (doubledGraph exTrpGraph) γ (exTrpFwdDart 3)
  set b3 := dartDeg (doubledGraph exTrpGraph) γ (exTrpBwdDart 3)
  have hnorm := exTrp_l1Norm_formula γ
  have ha0 : (1 : ℝ) ≤ |(f0 : ℝ)| := by
    have : (1 : ℝ) ≤ f0 := by exact_mod_cast h01
    rw [abs_of_pos (by linarith)]; exact this
  have ha2 : (1 : ℝ) ≤ |(f2 : ℝ)| := by
    have : (1 : ℝ) ≤ f2 := by exact_mod_cast h23
    rw [abs_of_pos (by linarith)]; exact this
  by_cases hc : f0 - b0 = 0
  · have hb0R : (1 : ℝ) ≤ |(b0 : ℝ)| := by
      have : (1 : ℝ) ≤ b0 := by exact_mod_cast (by omega : 1 ≤ b0)
      rw [abs_of_pos (by linarith)]; exact this
    have hb2R : (1 : ℝ) ≤ |(b2 : ℝ)| := by
      have : (1 : ℝ) ≤ b2 := by exact_mod_cast (by omega : 1 ≤ b2)
      rw [abs_of_pos (by linarith)]; exact this
    have hn1 : (0 : ℝ) ≤ |(f1 : ℝ)| := abs_nonneg _
    have hn2 : (0 : ℝ) ≤ |(b1 : ℝ)| := abs_nonneg _
    have hn3 : (0 : ℝ) ≤ |(f3 : ℝ)| := abs_nonneg _
    have hn4 : (0 : ℝ) ≤ |(b3 : ℝ)| := abs_nonneg _
    refine ⟨by rw [hnorm]; linarith, fun hle ↦ ?_⟩
    rw [hnorm] at hle
    have hf0_eq : f0 = 1 := by
      have h1 : |(f0 : ℝ)| = (f0 : ℝ) := abs_of_pos (by exact_mod_cast (by omega : 0 < f0))
      have h2 : (f0 : ℝ) ≤ 1 := by linarith
      have : f0 ≤ 1 := by exact_mod_cast h2
      omega
    have hf2_eq : f2 = 1 := by
      have h1 : |(f2 : ℝ)| = (f2 : ℝ) := abs_of_pos (by exact_mod_cast (by omega : 0 < f2))
      have h2 : (f2 : ℝ) ≤ 1 := by linarith
      have : f2 ≤ 1 := by exact_mod_cast h2
      omega
    have hf1_eq : f1 = 0 := by exact_mod_cast abs_eq_zero.mp (by linarith : |(f1 : ℝ)| = 0)
    have hf3_eq : f3 = 0 := by exact_mod_cast abs_eq_zero.mp (by linarith : |(f3 : ℝ)| = 0)
    have hb0_eq : b0 = 1 := by omega
    have hb1_eq : b1 = 0 := by omega
    have hb2_eq : b2 = 1 := by omega
    have hb3_eq : b3 = 0 := by omega
    have hchk : ∀ d' ∈ doubledOrient exTrpGraph,
        dartDeg (doubledGraph exTrpGraph) γ d' =
          dartDeg (doubledGraph exTrpGraph) exTrpMinBeta d' := fun d' hd' ↦ by
      rw [exTrpMinBeta_dartDeg_of_mem hd']
      rcases exTrp_dart_cases d' hd' with hd_eq | hd_eq <;> rw [hd_eq]
      · generalize d'.1.1.1 = k; rw [exTrpFwdDart_edge]; fin_cases k
        · exact hf0_eq
        · exact hf1_eq
        · exact hf2_eq
        · exact hf3_eq
      · generalize d'.1.1.1 = k; rw [exTrpBwdDart_edge]; fin_cases k
        · exact hb0_eq
        · exact hb1_eq
        · exact hb2_eq
        · exact hb3_eq
    exact ext_dartDeg _ fun d ↦ by
      by_cases hd : d ∈ doubledOrient exTrpGraph
      · exact hchk d hd
      · have hr := hchk _ ((TauCeti.SerreGraph.IsOrientation.mem_rev_iff _
          (doubledOrient_isOrientation exTrpGraph) d).mpr hd)
        rw [dartDeg_rev, dartDeg_rev] at hr; omega
  · have h1 : (1 : ℝ) ≤ |(f1 : ℝ)| + |(b1 : ℝ)| := by
      have hab : (1 : ℤ) ≤ |f1 - b1| := by rcases abs_cases (f1 - b1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact (show (1 : ℝ) ≤ |(f1 : ℝ) - (b1 : ℝ)| by exact_mod_cast hab).trans (abs_sub _ _)
    have h3 : (1 : ℝ) ≤ |(f3 : ℝ)| + |(b3 : ℝ)| := by
      have hab : (1 : ℤ) ≤ |f3 - b3| := by rcases abs_cases (f3 - b3) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact (show (1 : ℝ) ≤ |(f3 : ℝ) - (b3 : ℝ)| by exact_mod_cast hab).trans (abs_sub _ _)
    have hge : 22 ≤ l1Norm (doubledGraph exTrpGraph) (doubledMetric exTrpMetric) γ := by
      rw [hnorm]; linarith [abs_nonneg (b0 : ℝ), abs_nonneg (b2 : ℝ)]
    exact ⟨by linarith, fun hle ↦ by linarith⟩

/-- `exTrpMinBeta` is disconnected (`supp(exTrpMinBeta)` separates `{0, 1}` from `{2, 3}`). -/
theorem exTrpMinBeta_not_isConnected : ¬ IsConnected (doubledGraph exTrpGraph) exTrpMinBeta := by
  intro hconn; rw [isConnected_def] at hconn
  have hv0 : (0 : Fin 4) ∈ V(suppGraph (doubledGraph exTrpGraph) exTrpMinBeta) := by
    rw [vertexSet_suppGraph, mem_ofPred_eq]
    exact ⟨(0, false), (exTrpMinBeta_mem_suppEdges_iff _).mpr (Or.inl rfl), ⟨1, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hv2 : (2 : Fin 4) ∈ V(suppGraph (doubledGraph exTrpGraph) exTrpMinBeta) := by
    rw [vertexSet_suppGraph, mem_ofPred_eq]
    exact ⟨(2, false), (exTrpMinBeta_mem_suppEdges_iff _).mpr (Or.inr rfl), ⟨3, Or.inl ⟨rfl, rfl⟩⟩⟩
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hconn.reachable hv0 hv2)
  have hstay : ∀ {x y : Fin 4}, (suppGraph (doubledGraph exTrpGraph) exTrpMinBeta).Walk x y →
      (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) := fun q hx ↦ by
    induction q with
    | nil => exact hx
    | @cons a b _ e he _ ih =>
      apply ih
      have he02 := (exTrpMinBeta_mem_suppEdges_iff e).mp (edgeSet_suppGraph _ _ ▸ he.edge_mem)
      have hlink : exTrpGraph.IsLink e.1 a b :=
        (doubledGraph_isLink exTrpGraph e a b).mp ((suppGraph_le (doubledGraph exTrpGraph)
          exTrpMinBeta).isLink_mono he)
      rw [exTrpGraph_isLink] at hlink
      rcases he02 with h0 | h0 <;> rw [h0] at hlink <;>
        rcases hx with rfl | rfl <;> simp at hlink <;> tauto
  rcases hstay p (Or.inl rfl) with h | h <;> cases h

/-- Algorithm 3 on `exTrpGraph` selects `exTrpMinBeta` and outputs a walk of length `24`
(`2 * 10 + 4`), whereas the connected `4`-cycle walk `0 → 1 → 2 → 3 → 0` is valid with length
`22 < 24` (Remark `L680--682`). -/
theorem exTrp_algorithm3_not_optimal :
    let algWalk := trpAlgorithm exTrpGraph exTrpGraph_connected exTrpGraph_noIsolated
      exTrpMetric_isMetric exTrpTask_isTaskMatrix exTrpTask_ne_zero (exTrpVert 0)
    pathLength exTrpGraph exTrpMetric algWalk = 24 ∧
      (∃ p_opt : exTrpGraph.toSerreGraph.Path (exTrpVert 0) (exTrpVert 0),
        IsValidTrpWalk exTrpGraph exTrpTask (exTrpVert 0) p_opt ∧
        pathLength exTrpGraph exTrpMetric p_opt = 22) ∧
      ¬ IsOptimalTrpWalk exTrpGraph exTrpMetric exTrpTask (exTrpVert 0) algWalk := by
  let _ : Finite V(doubledGraph exTrpGraph) := doubledGraph_finite_vertexSet exTrpGraph
  let _ : Finite E(doubledGraph exTrpGraph) := doubledGraph_finite_edgeSet exTrpGraph
  have hsel_eq : trpSelectedChain exTrpGraph exTrpGraph_noIsolated exTrpMetric_isMetric
      exTrpTask (exTrpVert 0) = exTrpMinBeta :=
    (exTrpMinBeta_unique_min (trpSelectedChain_mem _ _ _ _ _)).2
      (exTrpMinBeta_l1Norm ▸ trpSelectedChain_isMin _ _ _ _ _ exTrpMinBeta_mem)
  let G' := doubledGraph exTrpGraph; let H := suppGraph G' exTrpMinBeta
  let GH := G'.contractEdges E(H); let W := G'.contractProj E(H) '' V(H)
  have hlink01 : H.IsLink ((0 : Fin 4), false) 0 1 :=
    ((suppGraph_le G' exTrpMinBeta).isLink_iff
      (by rw [edgeSet_suppGraph, exTrpMinBeta_mem_suppEdges_iff]; exact Or.inl rfl)).mpr
      (Or.inl ⟨rfl, rfl⟩)
  have hlink23 : H.IsLink ((2 : Fin 4), false) 2 3 :=
    ((suppGraph_le G' exTrpMinBeta).isLink_iff
      (by rw [edgeSet_suppGraph, exTrpMinBeta_mem_suppEdges_iff]; exact Or.inr rfl)).mpr
      (Or.inl ⟨rfl, rfl⟩)
  have hw01 : G'.contractProj E(H) 0 = G'.contractProj E(H) 1 :=
    (contractProj_eq_iff_of_subgraph (suppGraph_le G' exTrpMinBeta) trivial).mpr
      (Or.inr hlink01.reachable)
  have hw23 : G'.contractProj E(H) 2 = G'.contractProj E(H) 3 :=
    (contractProj_eq_iff_of_subgraph (suppGraph_le G' exTrpMinBeta) trivial).mpr
      (Or.inr hlink23.reachable)
  have hw_ne : G'.contractProj E(H) 1 ≠ G'.contractProj E(H) 2 := fun heq ↦ by
    rcases (contractProj_eq_iff_of_subgraph (suppGraph_le G' exTrpMinBeta) trivial).mp heq with
      h | hr
    · cases h
    · exact exTrpMinBeta_not_isConnected <| by
        rw [isConnected_def, Graph.connected_iff_forall_reachable]
        have h02 : H.Reachable 0 2 := hlink01.reachable.trans hr
        have hall : ∀ z : Fin 4, H.Reachable 0 z := fun z ↦ by
          fin_cases z
          · exact Graph.Reachable.refl hlink01.left_mem
          · exact hlink01.reachable
          · exact h02
          · exact h02.trans hlink23.reachable
        exact ⟨⟨0, hlink01.left_mem⟩, fun x y _ _ ↦ (hall x).symm.trans (hall y)⟩
  have hlink_GH : GH.IsLink ((1 : Fin 4), false)
      (G'.contractProj E(H) 1) (G'.contractProj E(H) 2) := by
    rw [Graph.contractEdges_isLink]
    exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩,
      by rw [edgeSet_suppGraph, exTrpMinBeta_mem_suppEdges_iff]; decide, rfl, rfl⟩
  let T₀ := Graph.banana (G'.contractProj E(H) 1) (G'.contractProj E(H) 2) {((1 : Fin 4), false)}
  have hT₀_le : T₀ ≤ GH :=
    { vertexSet_mono := fun x hx ↦ by
        rcases hx with rfl | rfl <;> [exact hlink_GH.left_mem; exact hlink_GH.right_mem]
      isLink_mono := fun e x y h ↦ by
        rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact hlink_GH; exact hlink_GH.symm] }
  have hT₀_W : W ⊆ V(T₀) := by
    rintro _ ⟨x, _, rfl⟩
    change G'.contractProj E(H) x = G'.contractProj E(H) 1 ∨
      G'.contractProj E(H) x = G'.contractProj E(H) 2
    fin_cases x <;> [exact Or.inl hw01; exact Or.inl rfl; exact Or.inr rfl; exact Or.inr hw23.symm]
  have hT₀_w : subgraphWeight (doubledMetric exTrpMetric) T₀ = 10 := by
    have hfin : E(T₀).Finite := Set.finite_singleton _
    rw [subgraphWeight_eq_sum _ hfin,
      show hfin.toFinset = {((1 : Fin 4), false)} by ext e; simp [T₀], Finset.sum_singleton]; rfl
  have hT₀_min : IsMinSteinerTree GH (doubledMetric exTrpMetric) W T₀ :=
    (isMinSteinerTree_def _ _ _ _).mpr
      ⟨(isSteinerTree_def _ _ _).mpr ⟨hT₀_le, Graph.isTree_banana_singleton hw_ne _, hT₀_W⟩,
       fun T' hT' ↦ by
        obtain ⟨hT'le, hT'tree, hT'W⟩ := (isSteinerTree_def _ _ _).mp hT'
        rw [hT₀_w]
        have hneE : E(T').Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          obtain ⟨p, _⟩ := (hT'tree.connected.reachable
            (hT'W ⟨1, hlink01.right_mem, rfl⟩) (hT'W ⟨2, hlink23.left_mem, rfl⟩)).exists_isPath
          have hne' : G'.contractProj E(H) 1 ≠ G'.contractProj E(H) 2 := hw_ne
          generalize G'.contractProj E(H) 1 = x at p hne'
          generalize G'.contractProj E(H) 2 = y at p hne'
          cases p with
          | nil => exact hne' rfl
          | cons _ he _ => exact absurd (hemp ▸ he.edge_mem) (Set.notMem_empty _)
        obtain ⟨e, heT'⟩ := hneE
        have hfin' : E(T').Finite := ((Set.toFinite E(G')).sdiff).subset
          (Graph.edgeSet_contractEdges G' E(H) ▸ hT'le.edgeSet_mono)
        rw [subgraphWeight_eq_sum _ hfin']
        have heGH := hT'le.edgeSet_mono heT'
        rw [Graph.edgeSet_contractEdges] at heGH
        have hnot : e ∉ suppEdges (doubledGraph exTrpGraph) exTrpMinBeta :=
          edgeSet_suppGraph (doubledGraph exTrpGraph) exTrpMinBeta ▸ heGH.2
        rw [exTrpMinBeta_mem_suppEdges_iff] at hnot
        have hμe : doubledMetric exTrpMetric e = 10 := by
          obtain ⟨k, b⟩ := e; dsimp only at hnot ⊢
          fin_cases k
          · exact absurd (Or.inl rfl) hnot
          · rfl
          · exact absurd (Or.inr rfl) hnot
          · rfl
        exact hμe ▸ Finset.single_le_sum (fun f hf ↦ by
          have hfGH : f ∈ E(G') \ E(H) :=
            Graph.edgeSet_contractEdges G' E(H) ▸ hT'le.edgeSet_mono (hfin'.mem_toFinset.mp hf)
          exact ((isMetric_def _ _).mp
            (isMetric_doubledMetric exTrpGraph exTrpMetric_isMetric) f hfGH.1).le)
          (hfin'.mem_toFinset.mpr heT')⟩
  have hmin_props := mem_trpCandidateSet_props exTrpGraph exTrpTask_isTaskMatrix
    exTrpTask_ne_zero exTrpMinBeta_mem
  have halg_len : pathLength exTrpGraph exTrpMetric
      (trpAlgorithm exTrpGraph exTrpGraph_connected exTrpGraph_noIsolated
        exTrpMetric_isMetric exTrpTask_isTaskMatrix exTrpTask_ne_zero (exTrpVert 0)) = 24 := by
    rw [trpAlgorithm_def, pathLength_trpWalkOfChain]
    have hlen_min := hsCdpDetect_lengthMetric G' (doubledGraph_connected exTrpGraph
      exTrpGraph_connected) (isMetric_doubledMetric exTrpGraph exTrpMetric_isMetric)
      hmin_props.2.2.1 hmin_props.2.1 hT₀_min
    have hcongr : ∀ {c₁ c₂ : Chain1 G'} (h : c₁ = c₂) (hc₁ : c₁ ≠ 0) (hcH₁ : c₁ ∈ H1 G')
        (hc₂ : c₂ ≠ 0) (hcH₂ : c₂ ∈ H1 G'),
        (hsCdpDetect G' (doubledGraph_connected exTrpGraph exTrpGraph_connected)
          (isMetric_doubledMetric exTrpGraph exTrpMetric_isMetric) hc₁ hcH₁).lengthMetric
          (doubledMetric exTrpMetric) =
        (hsCdpDetect G' (doubledGraph_connected exTrpGraph exTrpGraph_connected)
          (isMetric_doubledMetric exTrpGraph exTrpMetric_isMetric) hc₂ hcH₂).lengthMetric
          (doubledMetric exTrpMetric) := fun h _ _ _ _ ↦ by subst h; rfl
    rw [hcongr hsel_eq _ _ hmin_props.2.2.1 hmin_props.2.1, hlen_min, hT₀_w, exTrpMinBeta_l1Norm]
    norm_num
  let a01 := exTrpGraph.toSerreGraphArrow ⟨0, trivial⟩ (exTrpVert 0) (exTrpVert 1)
    (Or.inl ⟨rfl, rfl⟩)
  let a12 := exTrpGraph.toSerreGraphArrow ⟨1, trivial⟩ (exTrpVert 1) (exTrpVert 2)
    (Or.inl ⟨rfl, rfl⟩)
  let a23 := exTrpGraph.toSerreGraphArrow ⟨2, trivial⟩ (exTrpVert 2) (exTrpVert 3)
    (Or.inl ⟨rfl, rfl⟩)
  let a30 := exTrpGraph.toSerreGraphArrow ⟨3, trivial⟩ (exTrpVert 3) (exTrpVert 0)
    (Or.inl ⟨rfl, rfl⟩)
  let p_opt : exTrpGraph.toSerreGraph.Path (exTrpVert 0) (exTrpVert 0) :=
    (((Quiver.Path.nil.cons a01).cons a12).cons a23).cons a30
  have hp_valid : IsValidTrpWalk exTrpGraph exTrpTask (exTrpVert 0) p_opt := by
    rw [isValidTrpWalk_def]; intro u w; dsimp only [p_opt]
    simp only [walkTransitionCount_cons, walkTransitionCount_nil]
    have hu : u = exTrpVert u.1 := Subtype.ext rfl
    have hw : w = exTrpVert w.1 := Subtype.ext rfl
    have hinj : ∀ a b : Fin 4, (exTrpVert a = exTrpVert b) ↔ a = b :=
      fun _ _ ↦ ⟨fun h ↦ congrArg Subtype.val h, congrArg _⟩
    have hval : ∀ k : Fin 4, (exTrpVert k).1 = k := fun _ ↦ rfl
    rw [hu, hw]; generalize u.1 = i; generalize w.1 = j
    fin_cases i <;> fin_cases j <;> simp [exTrpTask, hinj, hval]
  have hp_len : pathLength exTrpGraph exTrpMetric p_opt = 22 := by
    dsimp only [p_opt]; simp only [pathLength_cons, pathLength_nil]
    rw [show a01.1.1.1 = 0 from congrArg Subtype.val (exTrpGraph.toSerreGraphArrow_edge _ _ _ _),
      show a12.1.1.1 = 1 from congrArg Subtype.val (exTrpGraph.toSerreGraphArrow_edge _ _ _ _),
      show a23.1.1.1 = 2 from congrArg Subtype.val (exTrpGraph.toSerreGraphArrow_edge _ _ _ _),
      show a30.1.1.1 = 3 from congrArg Subtype.val (exTrpGraph.toSerreGraphArrow_edge _ _ _ _)]
    norm_num [exTrpMetric]
  exact ⟨halg_len, ⟨p_opt, hp_valid, hp_len⟩,
    fun hopt ↦ by linarith [((isOptimalTrpWalk_def _ _ _ _ _).mp hopt).2 p_opt hp_valid]⟩

end DisconnectedRemark

end Papers.arxiv_2503_09087
