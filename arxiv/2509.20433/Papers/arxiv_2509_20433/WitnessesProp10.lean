module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.ObsEquivPromotion
import Papers.arxiv_2509_20433.ObsEquivNoColliders
import Mathlib.Tactic.FinCases

/-!
# Proposition 10 Joint-Hypothesis Non-Vacuity Witness (`Fin 3`, Nonempty Selected Set)

Provides an unconditional `Fin 3` witness (`prop10_repaired_fin3_witness`) exhibiting two distinct
liftable smDGs `G₁ ≠ G₂` with nonempty canonical selected vertex set (`card S = 1`), equivalent
latent projections after selected-vertex promotion (`SmDG.obsEquiv_of_promote_slp_obsEquiv`), and
observational equivalence (`SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv`).

## Main declarations

- `Papers.«arxiv-2509.20433».prop10_repaired_fin3_witness`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, `subsec:leveraging-mdag`: Proposition 10
  (`prop:equivalence`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe v

private lemma inN10 {V : Type*} {G : Digraph V} {u w : V} (h : G.Adj u w) :
    u ∈ G.inNeighborSet w := Digraph.mem_inNeighborSet_iff.mpr h

private lemma fin3_cases10 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private abbrev prop10G1 : SmDG (Fin 3) where
  dirGraph := { Adj := fun u w ↦ u = 0 ∧ w = 1 }
  margSys := IndependenceSystem.ofGenerator {{0, 1}, {2}}
  selSys := IndependenceSystem.ofGenerator {{2}}

private abbrev prop10G2 : SmDG (Fin 3) where
  dirGraph := ⊥
  margSys := IndependenceSystem.ofGenerator {{0, 1}, {2}}
  selSys := IndependenceSystem.ofGenerator {{2}}

private lemma prop10_no_spec (G : SmDG (Fin 3))
    (hs : G.selSys = IndependenceSystem.ofGenerator {{2}})
    (hd : ∀ u v, G.dirGraph.Adj u v → u = 0 ∧ v = 1) (u v : Fin 3) :
    ¬ G.IsSpecialEdge u v := by
  intro h; obtain ⟨hadj, ha, _⟩ := G.isSpecialEdge_iff.mp h; rcases hd u v hadj with ⟨rfl, _⟩
  rw [hs] at ha
  rcases IndependenceSystem.mem_ofGenerator_iff.mp ha with h0 | ⟨_, rfl, hs'⟩
  · exact Set.singleton_ne_empty _ h0
  · exact absurd (hs' rfl : (0 : Fin 3) ∈ ({2} : Set (Fin 3))) (by decide)

private abbrev prop10Dag1 : CausalDAG (Fin 3 ⊕ Unit) :=
  let g : Digraph (CausalVertex (Fin 3 ⊕ Unit) (Fin 3) PEmpty) :=
    { Adj := fun u w ↦ match u, w with
        | .vis (.inl 0), .vis (.inl 1) => True
        | .vis (.inl 2), .vis (.inr ()) => True
        | .marg 0, .vis (.inl 0) => True
        | .marg 0, .vis (.inl 1) => True
        | .marg 1, .vis (.inl 2) => True
        | .marg 2, .vis (.inr ()) => True
        | _, _ => False }
  { M := Fin 3, S := PEmpty, graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel (fun u m ↦ by cases u <;> simp [g])
      (fun s _ ↦ s.elim) (Digraph.isAcyclic_iff.mpr fun v h ↦ by
        let rk : Fin 3 ⊕ Unit → ℕ | .inl i => i.1 | .inr () => 3
        have hrk : ∀ u w, g.Adj (.vis u) (.vis w) → rk u < rk w := fun u w hw ↦ by
          rcases u with a | _ <;> rcases w with b | _
          · rcases fin3_cases10 a with rfl | rfl | rfl <;>
              rcases fin3_cases10 b with rfl | rfl | rfl <;>
              first | exact False.elim hw | (dsimp only [rk]; decide)
          · rcases fin3_cases10 a with rfl | rfl | rfl <;>
              first | exact False.elim hw | (dsimp only [rk]; decide)
          · exact False.elim hw
          · exact False.elim hw
        have hlt : ∀ {u w}, Relation.TransGen (Digraph.mk fun a b : Fin 3 ⊕ Unit ↦
            g.Adj (.vis a) (.vis b)).Adj u w → rk u < rk w := by
          intro u w huw
          induction huw with
          | single h1 => exact hrk _ _ h1
          | tail _ h2 ih => exact lt_trans ih (hrk _ _ h2)
        exact lt_irrefl _ (hlt h)) (fun _ _ h ↦ h) }

private abbrev prop10Dag2 : CausalDAG (Fin 3 ⊕ Unit) :=
  let g : Digraph (CausalVertex (Fin 3 ⊕ Unit) (Fin 3) PEmpty) :=
    { Adj := fun u w ↦ match u, w with
        | .vis (.inl 2), .vis (.inr ()) => True
        | .marg 0, .vis (.inl 0) => True
        | .marg 0, .vis (.inl 1) => True
        | .marg 1, .vis (.inl 2) => True
        | .marg 2, .vis (.inr ()) => True
        | _, _ => False }
  { M := Fin 3, S := PEmpty, graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel (fun u m ↦ by cases u <;> simp [g])
      (fun s _ ↦ s.elim) (Digraph.isAcyclic_iff.mpr fun v h ↦ by
        let rk : Fin 3 ⊕ Unit → ℕ | .inl i => i.1 | .inr () => 3
        have hrk : ∀ u w, g.Adj (.vis u) (.vis w) → rk u < rk w := fun u w hw ↦ by
          rcases u with a | _ <;> rcases w with b | _
          · rcases fin3_cases10 a with rfl | rfl | rfl <;>
              rcases fin3_cases10 b with rfl | rfl | rfl <;>
              exact False.elim hw
          · rcases fin3_cases10 a with rfl | rfl | rfl <;>
              first | exact False.elim hw | (dsimp only [rk]; decide)
          · exact False.elim hw
          · exact False.elim hw
        have hlt : ∀ {u w}, Relation.TransGen (Digraph.mk fun a b : Fin 3 ⊕ Unit ↦
            g.Adj (.vis a) (.vis b)).Adj u w → rk u < rk w := by
          intro u w huw
          induction huw with
          | single h1 => exact hrk _ _ h1
          | tail _ h2 ih => exact lt_trans ih (hrk _ _ h2)
        exact lt_irrefl _ (hlt h)) (fun _ _ h ↦ h) }

private lemma prop10_dag1_obsEquiv_dag2 (γ : Fin 3 ⊕ Unit → Type v) [∀ x, Fintype (γ x)] :
    Papers.arxiv_2509_20433.ObsEquiv prop10Dag1 prop10Dag2 γ := by
  classical
  have hSub : prop10Dag2.toCausalGraph.SubgraphEmbedding prop10Dag1.toCausalGraph :=
    { embM := Function.Embedding.refl _, embS := Function.Embedding.refl _
      map_adj := fun {u w} h ↦ by
        rcases u with ((a | _) | m | s) <;> rcases w with ((b | _) | m' | s') <;>
          try exact s.elim
        all_goals try exact s'.elim
        · rcases fin3_cases10 a with rfl | rfl | rfl <;>
            rcases fin3_cases10 b with rfl | rfl | rfl <;> exact False.elim h
        · rcases fin3_cases10 a with rfl | rfl | rfl <;> exact h
        · simp [prop10Dag2] at h
        · rcases fin3_cases10 b with rfl | rfl | rfl <;> exact False.elim h
        · exact False.elim h
        · exact False.elim h
        · have hm : (m : Fin 3) = 0 ∨ (m : Fin 3) = 1 ∨ (m : Fin 3) = 2 := fin3_cases10 m
          rcases hm with rfl | rfl | rfl <;>
            rcases fin3_cases10 b with rfl | rfl | rfl <;> exact h
        · have hm : (m : Fin 3) = 0 ∨ (m : Fin 3) = 1 ∨ (m : Fin 3) = 2 := fin3_cases10 m
          rcases hm with rfl | rfl | rfl <;> exact h
        · simp [prop10Dag2] at h }
  have hDom21 : ObsDominates prop10Dag2 prop10Dag1 γ := obsDominates_of_isSubgraph hSub γ
  have hDom12 : ObsDominates prop10Dag1 prop10Dag2 γ := by
    rw [obsDominates_iff]; intro p hp; obtain ⟨P₁, hsel₁, rfl⟩ := mem_smoModel_iff.mp hp
    have hne : ∀ x, Nonempty (γ x) := by
      rw [smoSelProb_def, tsum_fintype] at hsel₁
      obtain ⟨x₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsel₁.ne'
      exact fun x ↦ ⟨x₀ x⟩
    let _ := hne
    let dV : ∀ x, γ x := fun x ↦ Classical.arbitrary (γ x)
    let dm₁ : ∀ m : Fin 3, P₁.αM m := fun m ↦ (P₁.instNonemptyαM m).some
    let asg0 (xm0 : P₁.αM 0) (x0 : γ (.inl 0)) : ∀ w : prop10Dag1.Vertex, P₁.vertexSpace w :=
      P₁.mkAssign (fun | .inl 0 => x0 | x => dV x)
        (fun | 0 => xm0 | 1 => dm₁ 1 | 2 => dm₁ 2) P₁.zeroS
    let q01 (p01 : γ (.inl 0) × γ (.inl 1)) : ℝ :=
      ∑ xm0 : P₁.αM 0,
        P₁.K (.marg 0) (fun u ↦ asg0 xm0 p01.1 u.1) xm0 *
        indEq p01.1 (P₁.visFun (.inl 0) (fun u ↦ asg0 xm0 p01.1 u.1)) *
        indEq p01.2 (P₁.visFun (.inl 1) (fun u ↦ asg0 xm0 p01.1 u.1))
    have hM0_in (xm0 : P₁.αM 0) (x0 : γ (.inl 0)) :
        (fun u : prop10Dag1.graph.inNeighborSet (.marg 0) ↦ asg0 xm0 x0 u.1) =
        (fun u : prop10Dag1.graph.inNeighborSet (.marg 0) ↦
          P₁.mkAssign dV dm₁ P₁.zeroS u.1) := funext fun ⟨u, hu⟩ ↦ by
      rw [Digraph.mem_inNeighborSet_iff] at hu
      rcases u with _ | _ | s
      · simp [prop10Dag1] at hu
      · simp [prop10Dag1] at hu
      · exact s.elim
    have hV0_in (xm0 : P₁.αM 0) (x0 x0' : γ (.inl 0)) :
        (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inl 0)) ↦ asg0 xm0 x0 u.1) =
        (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inl 0)) ↦
          asg0 xm0 x0' u.1) := funext fun ⟨u, hu⟩ ↦ by
      rw [Digraph.mem_inNeighborSet_iff] at hu
      rcases u with (a | _) | m | s
      · rcases fin3_cases10 a with rfl | rfl | rfl <;> simp [prop10Dag1] at hu
      · exact False.elim hu
      · have hm : (m : Fin 3) = 0 ∨ (m : Fin 3) = 1 ∨ (m : Fin 3) = 2 := fin3_cases10 m
        rcases hm with rfl | rfl | rfl
        · dsimp only [asg0]; rw [P₁.mkAssign_marg, P₁.mkAssign_marg]
        · simp [prop10Dag1] at hu
        · simp [prop10Dag1] at hu
      · exact s.elim
    have hq01 : IsProbDist q01 := by
      rw [isProbDist_iff]
      refine ⟨fun p01 ↦ Finset.sum_nonneg fun xm0 _ ↦ mul_nonneg (mul_nonneg
        (P₁.isCPT.nonneg _ _ _) (indEq_nonneg _ _)) (indEq_nonneg _ _), ?_⟩
      rw [Fintype.sum_prod_type]
      simp_rw [q01]
      have h1 : (∑ x0 : γ (.inl 0), ∑ x1 : γ (.inl 1), ∑ xm0 : P₁.αM 0,
          P₁.K (.marg 0) (fun u ↦ asg0 xm0 x0 u.1) xm0 *
            indEq x0 (P₁.visFun (.inl 0) (fun u ↦ asg0 xm0 x0 u.1)) *
            indEq x1 (P₁.visFun (.inl 1) (fun u ↦ asg0 xm0 x0 u.1))) =
          ∑ x0 : γ (.inl 0), ∑ xm0 : P₁.αM 0,
            P₁.K (.marg 0) (fun u ↦ P₁.mkAssign dV dm₁ P₁.zeroS u.1) xm0 *
              indEq x0 (P₁.visFun (.inl 0) (fun u ↦ asg0 xm0 (dV (.inl 0)) u.1)) := by
        refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun xm0 _ ↦ ?_)
        rw [← Finset.mul_sum, hM0_in xm0 x0, hV0_in xm0 x0 (dV (.inl 0))]
        simp [indEq_eq_ite]
      rw [h1, Finset.sum_comm]
      have h2 : (∑ xm0 : P₁.αM 0, ∑ x0 : γ (.inl 0),
          P₁.K (.marg 0) (fun u ↦ P₁.mkAssign dV dm₁ P₁.zeroS u.1) xm0 *
            indEq x0 (P₁.visFun (.inl 0) (fun u ↦ asg0 xm0 (dV (.inl 0)) u.1))) =
          ∑ xm0 : P₁.αM 0,
            P₁.K (.marg 0) (fun u ↦ P₁.mkAssign dV dm₁ P₁.zeroS u.1) xm0 :=
        Finset.sum_congr rfl fun xm0 _ ↦ by
          rw [← Finset.mul_sum]; simp [indEq_eq_ite]
      rw [h2]
      exact (P₁.isCPT (.marg 0) _).sum_eq_one
    let αM₂ : Fin 3 → Type v | 0 => γ (.inl 0) × γ (.inl 1) | 1 => P₁.αM 1 | 2 => P₁.αM 2
    let _ : ∀ m, Fintype (αM₂ m) := fun
      | 0 => inferInstance | 1 => P₁.instFintypeαM 1 | 2 => P₁.instFintypeαM 2
    let _ : ∀ m, Nonempty (αM₂ m) := fun
      | 0 => ⟨(dV (.inl 0), dV (.inl 1))⟩ | 1 => P₁.instNonemptyαM 1 | 2 => P₁.instNonemptyαM 2
    let liftV (x : Fin 3 ⊕ Unit) (pa : paSp prop10Dag2 γ αM₂ (fun _ ↦ PEmpty) (.vis x)) :
        ∀ u : prop10Dag1.graph.inNeighborSet (.vis x), P₁.vertexSpace u.1 := fun ⟨u, hu⟩ ↦
      match u, hu with
      | .vis (.inl 2), hu => pa ⟨.vis (.inl 2), inN10 (by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases x with a | _
          · rcases fin3_cases10 a with rfl | rfl | rfl <;> exact False.elim hu
          · exact trivial)⟩
      | .vis (.inl 0), _ | .vis (.inl 1), _ | .vis (.inr ()), _ => ULift.up (dV _)
      | .marg 0, _ => dm₁ 0
      | .marg 1, hu => pa ⟨.marg 1, inN10 (by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases x with a | _
          · rcases fin3_cases10 a with rfl | rfl | rfl
            · exact False.elim hu
            · exact False.elim hu
            · exact trivial
          · exact False.elim hu)⟩
      | .marg 2, hu => pa ⟨.marg 2, inN10 (by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases x with a | _
          · rcases fin3_cases10 a with rfl | rfl | rfl <;> exact False.elim hu
          · exact trivial)⟩
      | .sel p, _ => p.elim
    let visF₂ : ∀ x : Fin 3 ⊕ Unit, paSp prop10Dag2 γ αM₂ (fun _ ↦ PEmpty) (.vis x) → γ x
      | .inl 0, pa => (pa ⟨.marg 0, inN10 trivial⟩).1
      | .inl 1, pa => (pa ⟨.marg 0, inN10 trivial⟩).2
      | .inl 2, pa => P₁.visFun (.inl 2) (liftV (.inl 2) pa)
      | .inr (), pa => P₁.visFun (.inr ()) (liftV (.inr ()) pa)
    let margK₂ : ∀ m : Fin 3, paSp prop10Dag2 γ αM₂ (fun _ ↦ PEmpty) (.marg m) → αM₂ m → ℝ
      | 0, _, y => q01 y
      | 1, _, y => P₁.K (.marg 1) (fun u ↦ P₁.mkAssign dV dm₁ P₁.zeroS u.1) y
      | 2, _, y => P₁.K (.marg 2) (fun u ↦ P₁.mkAssign dV dm₁ P₁.zeroS u.1) y
    let P₂ : CausalParam prop10Dag2.toCausalGraph γ :=
      CausalParam.ofKernels αM₂ (fun _ ↦ PEmpty) (fun p ↦ p.elim) visF₂ margK₂
        (fun p _ _ ↦ p.elim)
        (fun m _ ↦ match m with
          | 0 => hq01
          | 1 => P₁.isCPT (.marg 1) _
          | 2 => P₁.isCPT (.marg 2) _)
        (fun p _ ↦ p.elim)
    have hP₂_v x (pa : paSp prop10Dag2 γ αM₂ (fun _ ↦ PEmpty) (.vis x)) :
        P₂.visFun x pa = visF₂ x pa := nc_ofKernels_visFun x pa
    have hW xV : smoJointWeight P₂ xV = smoJointWeight P₁ xV := by
      let eM₁ : (∀ m : Fin 3, P₁.αM m) ≃ P₁.αM 0 × P₁.αM 1 × P₁.αM 2 :=
        ⟨fun f ↦ (f 0, f 1, f 2), fun p ↦ fun | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2,
          fun f ↦ funext fun i ↦ by rcases fin3_cases10 i with rfl | rfl | rfl <;> rfl,
          fun _ ↦ rfl⟩
      let eM₂ : (∀ m : Fin 3, P₂.αM m) ≃ (γ (.inl 0) × γ (.inl 1)) × P₁.αM 1 × P₁.αM 2 :=
        ⟨fun f ↦ (f 0, f 1, f 2), fun p ↦ fun | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2,
          fun f ↦ funext fun i ↦ by rcases fin3_cases10 i with rfl | rfl | rfl <;> rfl,
          fun _ ↦ rfl⟩
      rw [smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype,
        ← eM₁.symm.sum_comp, ← eM₂.symm.sum_comp]
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _]
      rw [Finset.sum_eq_single (xV (.inl 0), xV (.inl 1)) (fun p01 _ hp01 ↦
        Finset.sum_eq_zero fun xm1 _ ↦ Finset.sum_eq_zero fun xm2 _ ↦ by
          rw [bayesianJointDist_apply, prod_causalVertex, Fintype.prod_sum_type,
            Fin.prod_univ_three]
          simp only [P₂.K_vis_apply, hP₂_v, P₂.mkAssign_vis]
          dsimp only [visF₂]
          rw [P₂.mkAssign_marg]
          rw [show (eM₂.symm (p01, xm1, xm2) 0) = p01 from rfl]
          by_cases h0 : xV (.inl 0) = p01.1 <;> by_cases h1 : xV (.inl 1) = p01.2
          · exact absurd (Prod.ext h0.symm h1.symm) hp01
          · simp [indEq_of_ne h1]
          · simp [indEq_of_ne h0]
          · simp [indEq_of_ne h0]) (by simp)]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xm1 _ ↦ Finset.sum_congr rfl fun xm2 _ ↦ ?_
      rw [bayesianJointDist_apply, prod_causalVertex, Fintype.prod_sum_type, Fin.prod_univ_three,
        Fin.prod_univ_three, Fintype.prod_unique (ι := Unit), Fintype.prod_empty, mul_one]
      have hK0 : P₂.K (.marg 0) (fun u ↦ P₂.mkAssign xV (eM₂.symm ((xV (.inl 0), xV (.inl 1)),
          xm1, xm2)) P₂.zeroS u.1) (xV (.inl 0), xV (.inl 1)) = q01 (xV (.inl 0), xV (.inl 1)) := by
        dsimp only [P₂]; exact CausalParam.ofKernelsK_marg ..
      have hK1 : P₂.K (.marg 1) (fun u ↦ P₂.mkAssign xV (eM₂.symm ((xV (.inl 0), xV (.inl 1)),
          xm1, xm2)) P₂.zeroS u.1) xm1 =
          P₁.K (.marg 1) (fun u ↦ P₁.mkAssign dV dm₁ P₁.zeroS u.1) xm1 := by
        dsimp only [P₂]; exact CausalParam.ofKernelsK_marg ..
      have hK2 : P₂.K (.marg 2) (fun u ↦ P₂.mkAssign xV (eM₂.symm ((xV (.inl 0), xV (.inl 1)),
          xm1, xm2)) P₂.zeroS u.1) xm2 =
          P₁.K (.marg 2) (fun u ↦ P₁.mkAssign dV dm₁ P₁.zeroS u.1) xm2 := by
        dsimp only [P₂]; exact CausalParam.ofKernelsK_marg ..
      simp only [P₂.K_vis_apply, hP₂_v, P₂.mkAssign_vis, P₂.mkAssign_marg]
      dsimp only [visF₂]
      rw [P₂.mkAssign_marg]
      simp only [show (eM₂.symm ((xV (.inl 0), xV (.inl 1)), xm1, xm2) 0) =
        (xV (.inl 0), xV (.inl 1)) from rfl,
        show (eM₂.symm ((xV (.inl 0), xV (.inl 1)), xm1, xm2) 1) = xm1 from rfl,
        show (eM₂.symm ((xV (.inl 0), xV (.inl 1)), xm1, xm2) 2) = xm2 from rfl,
        indEq_self, mul_one, one_mul]
      rw [hK0, hK1, hK2]
      conv_rhs =>
        simp only [bayesianJointDist_apply, prod_causalVertex, Fintype.prod_sum_type,
          Fin.prod_univ_three, Fintype.prod_unique (ι := Unit),
          show (default : Unit) = () from rfl,
          Fintype.prod_empty, mul_one, P₁.K_vis_apply, P₁.mkAssign_vis, P₁.mkAssign_marg]
      simp_rw [show ∀ x : P₁.αM 0, (eM₁.symm (x, xm1, xm2) 0) = x from fun _ ↦ rfl,
        show ∀ x : P₁.αM 0, (eM₁.symm (x, xm1, xm2) 1) = xm1 from fun _ ↦ rfl,
        show ∀ x : P₁.αM 0, (eM₁.symm (x, xm1, xm2) 2) = xm2 from fun _ ↦ rfl]
      dsimp only [q01]
      rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xm0 _ ↦ ?_
      have hv0 : (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inl 0)) ↦
          asg0 xm0 (xV (.inl 0)) u.1) =
          (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inl 0)) ↦
            P₁.mkAssign xV (eM₁.symm (xm0, xm1, xm2)) P₁.zeroS u.1) :=
        funext fun ⟨u, hu⟩ ↦ by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases u with (a | _) | m | s
          · rcases fin3_cases10 a with rfl | rfl | rfl <;> simp [prop10Dag1] at hu
          · exact False.elim hu
          · have hm : (m : Fin 3) = 0 ∨ (m : Fin 3) = 1 ∨ (m : Fin 3) = 2 := fin3_cases10 m
            rcases hm with rfl | rfl | rfl
            · dsimp only [asg0]; rw [P₁.mkAssign_marg, P₁.mkAssign_marg]; rfl
            · simp [prop10Dag1] at hu
            · simp [prop10Dag1] at hu
          · exact s.elim
      have hv1 : (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inl 1)) ↦
          asg0 xm0 (xV (.inl 0)) u.1) =
          (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inl 1)) ↦
            P₁.mkAssign xV (eM₁.symm (xm0, xm1, xm2)) P₁.zeroS u.1) :=
        funext fun ⟨u, hu⟩ ↦ by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases u with (a | _) | m | s
          · rcases fin3_cases10 a with rfl | rfl | rfl
            · dsimp only [asg0]; rw [P₁.mkAssign_vis, P₁.mkAssign_vis]; rfl
            · simp [prop10Dag1] at hu
            · simp [prop10Dag1] at hu
          · exact False.elim hu
          · have hm : (m : Fin 3) = 0 ∨ (m : Fin 3) = 1 ∨ (m : Fin 3) = 2 := fin3_cases10 m
            rcases hm with rfl | rfl | rfl
            · dsimp only [asg0]; rw [P₁.mkAssign_marg, P₁.mkAssign_marg]; rfl
            · simp [prop10Dag1] at hu
            · simp [prop10Dag1] at hu
          · exact s.elim
      have hv2 : liftV (.inl 2) (fun u ↦ P₂.mkAssign xV (eM₂.symm ((xV (.inl 0), xV (.inl 1)),
          xm1, xm2)) P₂.zeroS u.1) =
          (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inl 2)) ↦
            P₁.mkAssign xV (eM₁.symm (xm0, xm1, xm2)) P₁.zeroS u.1) :=
        funext fun ⟨u, hu⟩ ↦ by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases u with (a | _) | m | s
          · rcases fin3_cases10 a with rfl | rfl | rfl <;> simp [prop10Dag1] at hu
          · exact False.elim hu
          · have hm : (m : Fin 3) = 0 ∨ (m : Fin 3) = 1 ∨ (m : Fin 3) = 2 := fin3_cases10 m
            rcases hm with rfl | rfl | rfl
            · simp [prop10Dag1] at hu
            · dsimp only [liftV]; rw [P₂.mkAssign_marg, P₁.mkAssign_marg]; rfl
            · simp [prop10Dag1] at hu
          · exact s.elim
      have hvS : liftV (.inr ()) (fun u ↦ P₂.mkAssign xV (eM₂.symm ((xV (.inl 0), xV (.inl 1)),
          xm1, xm2)) P₂.zeroS u.1) =
          (fun u : prop10Dag1.graph.inNeighborSet (.vis (.inr ())) ↦
            P₁.mkAssign xV (eM₁.symm (xm0, xm1, xm2)) P₁.zeroS u.1) :=
        funext fun ⟨u, hu⟩ ↦ by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases u with (a | _) | m | s
          · rcases fin3_cases10 a with rfl | rfl | rfl
            · simp [prop10Dag1] at hu
            · simp [prop10Dag1] at hu
            · dsimp only [liftV]; rw [P₂.mkAssign_vis, P₁.mkAssign_vis]
          · exact False.elim hu
          · have hm : (m : Fin 3) = 0 ∨ (m : Fin 3) = 1 ∨ (m : Fin 3) = 2 := fin3_cases10 m
            rcases hm with rfl | rfl | rfl
            · simp [prop10Dag1] at hu
            · simp [prop10Dag1] at hu
            · dsimp only [liftV]; rw [P₂.mkAssign_marg, P₁.mkAssign_marg]; rfl
          · exact s.elim
      have hm1' : (fun u : prop10Dag1.graph.inNeighborSet (.marg 1) ↦
          P₁.mkAssign dV dm₁ P₁.zeroS u.1) =
          (fun u : prop10Dag1.graph.inNeighborSet (.marg 1) ↦
            P₁.mkAssign xV (eM₁.symm (xm0, xm1, xm2)) P₁.zeroS u.1) :=
        funext fun ⟨u, hu⟩ ↦ by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases u with _ | _ | s <;>
            [simp [prop10Dag1] at hu; simp [prop10Dag1] at hu; exact s.elim]
      have hm2' : (fun u : prop10Dag1.graph.inNeighborSet (.marg 2) ↦
          P₁.mkAssign dV dm₁ P₁.zeroS u.1) =
          (fun u : prop10Dag1.graph.inNeighborSet (.marg 2) ↦
            P₁.mkAssign xV (eM₁.symm (xm0, xm1, xm2)) P₁.zeroS u.1) :=
        funext fun ⟨u, hu⟩ ↦ by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases u with _ | _ | s <;>
            [simp [prop10Dag1] at hu; simp [prop10Dag1] at hu; exact s.elim]
      rw [hM0_in, hv0, hv1, hv2, hvS, hm1', hm2']
      have hm0'' : (fun u : prop10Dag1.graph.inNeighborSet (.marg 0) ↦
          P₁.mkAssign dV dm₁ P₁.zeroS u.1) =
          (fun u : prop10Dag1.graph.inNeighborSet (.marg 0) ↦
            P₁.mkAssign xV (eM₁.symm (xm0, xm1, xm2)) P₁.zeroS u.1) :=
        funext fun ⟨u, hu⟩ ↦ by
          rw [Digraph.mem_inNeighborSet_iff] at hu
          rcases u with _ | _ | s <;>
            [simp [prop10Dag1] at hu; simp [prop10Dag1] at hu; exact s.elim]
      rw [hm0'']; ring
    have hDist := smoDist_eq_of_smoJointWeight_smul P₂ P₁ one_pos fun xV ↦ by
      rw [one_mul, hW xV]
    exact mem_smoModel_iff.mpr ⟨P₂, hDist.1.mpr hsel₁, hDist.2.symm⟩
  exact obsEquiv_iff.mpr (Set.Subset.antisymm
    (obsDominates_iff.mp hDom12) (obsDominates_iff.mp hDom21))

private lemma prop10_prom_iso1 (hLift₁ : prop10G1.IsLiftable)
    (eS : Unit ≃ (prop10G1.canDAG hLift₁).S) :
    Nonempty
      ((relabelVis (Equiv.sumCongr (Equiv.refl (Fin 3)) eS) prop10Dag1).toCausalGraph.NonVisIso
        (promoteSelWithNoise (prop10G1.canDAG hLift₁)).toCausalGraph) := by
  classical
  have hEmpty1 : IsEmpty prop10G1.SpecialEdgeType :=
    ⟨fun x ↦ prop10_no_spec prop10G1 rfl (fun _ _ h ↦ h) x.1.1 x.1.2 x.2⟩
  have hm01 : ({0, 1} : Set (Fin 3)) ∈ prop10G1.margSys.nonemptyMaxFaces := by
    rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
    refine ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, .inl rfl, .rfl⟩),
      fun C hC hsub ↦ ?_⟩, ⟨0, by simp⟩⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨D, rfl | rfl, hCD⟩
    · exact Set.empty_subset _
    · exact hCD
    · exact absurd (hCD (hsub (by simp)) : (0 : Fin 3) ∈ ({2} : Set (Fin 3))) (by decide)
  have hm2 : ({2} : Set (Fin 3)) ∈ prop10G1.margSys.nonemptyMaxFaces := by
    rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
    refine ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, .inr rfl, .rfl⟩),
      fun C hC hsub ↦ ?_⟩, ⟨2, rfl⟩⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨D, rfl | rfl, hCD⟩
    · exact Set.empty_subset _
    · exact absurd (hCD (hsub rfl) : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3))) (by decide)
    · exact hCD
  have hmCases (A : prop10G1.MargFaceType) :
      A = ⟨{0, 1}, hm01⟩ ∨ A = ⟨{2}, hm2⟩ := by
    rcases IndependenceSystem.mem_ofGenerator_iff.mp
      (IndependenceSystem.mem_maximalFaces_iff.mp
        (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).1).1 with
        h0 | ⟨D, rfl | rfl, hSub⟩
    · exact absurd h0 (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).2.ne_empty
    · refine .inl (Subtype.ext (Set.Subset.antisymm hSub
        ((IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).1).2
          (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, .inl rfl, .rfl⟩)) hSub)))
    · refine .inr (Subtype.ext (Set.Subset.antisymm hSub
        ((IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).1).2
          (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, .inr rfl, .rfl⟩)) hSub)))
  have hsEq : eS () = .inr ⟨{2}, by
      rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
      refine ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, rfl, .rfl⟩),
        fun C hC _ ↦ ?_⟩, ⟨2, rfl⟩⟩
      rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨_, rfl, hsub⟩
      · exact Set.empty_subset _
      · exact hsub⟩ := by
    rcases eS () with sp | B
    · exact (hEmpty1.false sp).elim
    · refine congrArg Sum.inr (Subtype.ext ?_)
      rcases IndependenceSystem.mem_ofGenerator_iff.mp
        (IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).1 with h0 | ⟨_, rfl, hsub⟩
      · exact absurd h0 (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).2.ne_empty
      · refine Set.Subset.antisymm hsub ((IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).2
          (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, rfl, .rfl⟩)) hsub)
  have hSUniq (s : (prop10G1.canDAG hLift₁).S) : s = eS () := by
    rw [← eS.apply_symm_apply s]
  have h012 : (CausalVertex.marg (.inr ⟨{0, 1}, hm01⟩) : (prop10G1.canDAG hLift₁).Vertex) ≠
      .marg (.inr ⟨{2}, hm2⟩) := fun h ↦ by
    have hs : ({0, 1} : Set (Fin 3)) = {2} :=
      congrArg Subtype.val (Sum.inr.inj (CausalVertex.marg.inj h))
    have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hs ▸ (by simp)
    exact absurd h0 (by decide)
  have hOrd1 (a b : Fin 3) : prop10G1.IsOrdinaryEdge a b ↔ a = 0 ∧ b = 1 := by
    rw [SmDG.isOrdinaryEdge_iff]
    refine ⟨And.left, fun h ↦ ⟨h, fun ⟨ha, _⟩ ↦ ?_⟩⟩
    rcases h with ⟨rfl, rfl⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp ha with h0 | ⟨_, rfl, hs'⟩
    · exact Set.singleton_ne_empty _ h0
    · exact absurd (hs' rfl : (0 : Fin 3) ∈ ({2} : Set (Fin 3))) (by decide)
  have hAdj1 (u₀ w₀ : (prop10G1.canDAG hLift₁).Vertex) :
      (prop10G1.canDAG hLift₁).graph.Adj u₀ w₀ ↔
        (u₀ = .vis 0 ∧ w₀ = .vis 1) ∨
        (u₀ = .vis 2 ∧ w₀ = .sel (eS ())) ∨
        (u₀ = .marg (.inr ⟨{0, 1}, hm01⟩) ∧ (w₀ = .vis 0 ∨ w₀ = .vis 1)) ∨
        (u₀ = .marg (.inr ⟨{2}, hm2⟩) ∧ w₀ = .vis 2) := by
    rcases u₀ with a | (sp | A) | (sp | B) <;> rcases w₀ with b | (sp' | A') | (sp' | B')
    all_goals try exact (hEmpty1.false sp).elim
    all_goals try exact (hEmpty1.false sp').elim
    · change prop10G1.IsOrdinaryEdge a b ↔ _
      rw [hOrd1]
      refine ⟨fun ⟨ha, hb⟩ ↦ .inl ⟨congrArg CausalVertex.vis ha, congrArg CausalVertex.vis hb⟩,
        fun h ↦ ?_⟩
      rcases h with ⟨h0, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
        [(cases h0; cases h1; exact ⟨rfl, rfl⟩); cases h1; cases h0; cases h0]
    · refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0,
        _⟩ <;> [cases h1; cases h1; cases h0; cases h0]
    · have hB2 : B'.1 = {2} := congrArg Subtype.val (Sum.inr.inj ((hSUniq (.inr B')).trans hsEq))
      refine ⟨fun ha ↦ .inr (.inl ⟨?_, ?_⟩), fun h ↦ ?_⟩
      · change a ∈ B'.1 at ha; rw [hB2] at ha; rcases ha with rfl; rfl
      · exact congrArg CausalVertex.sel (hSUniq _)
      · rcases h with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [cases h1; (cases h0; change (2 : Fin 3) ∈ B'.1; rw [hB2]; rfl); cases h0; cases h0]
    · refine ⟨fun hb ↦ ?_, fun h ↦ ?_⟩
      · change b ∈ A.1 at hb
        rcases hmCases A with rfl | rfl
        · rcases hb with rfl | rfl <;>
            [exact .inr (.inr (.inl ⟨rfl, .inl rfl⟩)); exact .inr (.inr (.inl ⟨rfl, .inr rfl⟩))]
        · rcases hb with rfl; exact .inr (.inr (.inr ⟨rfl, rfl⟩))
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, hb⟩ | ⟨h0, hb⟩ <;>
          [cases h0; cases h0;
            (cases h0; rcases hb with hb | hb <;> cases hb <;> [exact .inl rfl; exact .inr rfl]);
            (cases h0; cases hb; exact rfl)]
    · refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        [cases h0; cases h0; (rcases hb with hb | hb <;> cases hb); cases hb]
    · refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        [cases h0; cases h0; (rcases hb with hb | hb <;> cases hb); cases hb]
    all_goals
      refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  let eqM : Fin 3 ≃ (prop10G1.canDAG hLift₁).M ⊕ (prop10G1.canDAG hLift₁).S :=
    { toFun := fun
        | 0 => .inl (.inr ⟨{0, 1}, hm01⟩)
        | 1 => .inl (.inr ⟨{2}, hm2⟩)
        | 2 => .inr (eS ())
      invFun := fun
        | .inl (.inl sp) => (hEmpty1.false sp).elim
        | .inl (.inr A) => if (0 : Fin 3) ∈ A.1 then 0 else 1
        | .inr _ => 2
      left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun x ↦ by
        rcases x with (sp | A) | s
        · exact (hEmpty1.false sp).elim
        · rcases hmCases A with rfl | rfl <;> simp
        · exact congrArg Sum.inr (eS.apply_symm_apply s) }
  refine ⟨{ equivM := eqM, equivS := Equiv.refl _, adj_iff := ?_ }⟩
  intro u w
  rcases u with (a | s) | m | p <;> rcases w with (b | s') | m' | p' <;>
    try exact p.elim
  all_goals try exact p'.elim
  · change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.vis (.inl a)) (.vis (.inl b)) ↔
      prop10Dag1.graph.Adj (.vis (.inl a)) (.vis (.inl b))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
      · cases hu
      · cases hu; cases hw; rw [hAdj1] at hadj
        rcases hadj with ⟨h0, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [(cases h0; cases h1; trivial); cases h1; cases h0; cases h0]
    · rcases fin3_cases10 a with rfl | rfl | rfl <;>
        rcases fin3_cases10 b with rfl | rfl | rfl <;>
        simp [prop10Dag1] at h
      exact .inr ⟨.vis 0, .vis 1, rfl, rfl, (hAdj1 _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
  · obtain rfl : s' = eS () := hSUniq s'
    change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.vis (.inl a)) (.vis (.inr (eS ()))) ↔
      prop10Dag1.graph.Adj (.vis (.inl a)) (.vis (.inr (eS.symm (eS ()))))
    rw [eS.symm_apply_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
      · cases hu
      · cases hu; cases hw; rw [hAdj1] at hadj
        rcases hadj with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [cases h1; cases h0; cases h0; cases h0]
        trivial
    · rcases fin3_cases10 a with rfl | rfl | rfl <;> simp [prop10Dag1] at h
      exact .inr ⟨.vis 2, .sel (eS ()), rfl, rfl, (hAdj1 _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩
  · change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.vis (.inl a)) (.marg (eqM m')) ↔
      prop10Dag1.graph.Adj (.vis (.inl a)) (.marg m')
    refine ⟨fun h ↦ ?_, fun h ↦ by
        rcases fin3_cases10 a with rfl | rfl | rfl <;> simp [prop10Dag1] at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
    · cases hu
    · cases hu; rcases fin3_cases10 m' with rfl | rfl | rfl <;> cases hw
      · rw [hAdj1] at hadj
        rcases hadj with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [cases h1; cases h1; cases h0; cases h0]
      · rw [hAdj1] at hadj
        rcases hadj with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [cases h1; cases h1; cases h0; cases h0]
  · obtain rfl : s = eS () := hSUniq s
    change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.vis (.inr (eS ()))) (.vis (.inl b)) ↔
      prop10Dag1.graph.Adj (.vis (.inr (eS.symm (eS ())))) (.vis (.inl b))
    rw [eS.symm_apply_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by
        rcases fin3_cases10 b with rfl | rfl | rfl <;> simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, _, hadj⟩
    · cases hu
    · cases hu; rw [hAdj1] at hadj
      rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  · change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.vis (.inr s)) (.vis (.inr s')) ↔
      prop10Dag1.graph.Adj (.vis (.inr (eS.symm s))) (.vis (.inr (eS.symm s')))
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, _, hadj⟩
    · cases hu
    · cases hu; rw [hAdj1] at hadj
      rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  · change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.vis (.inr s)) (.marg (eqM m')) ↔
      prop10Dag1.graph.Adj (.vis (.inr (eS.symm s))) (.marg m')
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, _, hadj⟩
    · cases hu
    · cases hu; rw [hAdj1] at hadj
      rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  · change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.marg (eqM m)) (.vis (.inl b)) ↔
      prop10Dag1.graph.Adj (.marg m) (.vis (.inl b))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨s₀, _, hw⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
      · cases hw
      · cases hw; rcases fin3_cases10 m with rfl | rfl | rfl <;> cases hu
        · rw [hAdj1] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨h0, _⟩
          · cases h0
          · cases h0
          · rcases hb with hb | hb <;> cases hb <;> trivial
          · exact absurd h0 h012
        · rw [hAdj1] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hb⟩
          · cases h0
          · cases h0
          · exact absurd h0 h012.symm
          · cases hb; trivial
    · rcases fin3_cases10 m with rfl | rfl | rfl <;>
        rcases fin3_cases10 b with rfl | rfl | rfl <;>
        simp [prop10Dag1] at h
      · exact .inr ⟨_, _, rfl, rfl, (hAdj1 _ _).mpr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))⟩
      · exact .inr ⟨_, _, rfl, rfl, (hAdj1 _ _).mpr (.inr (.inr (.inl ⟨rfl, .inr rfl⟩)))⟩
      · exact .inr ⟨_, _, rfl, rfl, (hAdj1 _ _).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩
  · obtain rfl : s' = eS () := hSUniq s'
    change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.marg (eqM m)) (.vis (.inr (eS ()))) ↔
      prop10Dag1.graph.Adj (.marg m) (.vis (.inr (eS.symm (eS ()))))
    rw [eS.symm_apply_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
      · rcases fin3_cases10 m with rfl | rfl | rfl
        · simp [eqM] at hu
        · simp [eqM] at hu
        · trivial
      · rcases fin3_cases10 m with rfl | rfl | rfl <;> cases hu
        · cases hw; rw [hAdj1] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
            [cases h0; cases h0; (rcases h1 with h1 | h1 <;> cases h1); cases h1]
        · cases hw; rw [hAdj1] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
            [cases h0; cases h0; (rcases h1 with h1 | h1 <;> cases h1); cases h1]
    · rcases fin3_cases10 m with rfl | rfl | rfl <;> simp [prop10Dag1] at h
      exact .inl ⟨eS (), rfl, rfl⟩
  · change (promoteSelWithNoise (prop10G1.canDAG hLift₁)).graph.Adj
        (.marg (eqM m)) (.marg (eqM m')) ↔
      prop10Dag1.graph.Adj (.marg m) (.marg m')
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [prop10Dag1] at h⟩
    rcases h with ⟨s₀, _, hw⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
    · cases hw
    · rcases fin3_cases10 m' with rfl | rfl | rfl <;> cases hw <;>
        (rcases fin3_cases10 m with rfl | rfl | rfl <;> cases hu <;>
          (rw [hAdj1] at hadj
           rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
             [cases h0; cases h0; (rcases h1 with h1 | h1 <;> cases h1); cases h1]))

private lemma prop10_prom_iso2 {hLift₁ : prop10G1.IsLiftable} (hLift₂ : prop10G2.IsLiftable)
    (eS₁ : Unit ≃ (prop10G1.canDAG hLift₁).S)
    (eS : (prop10G1.canDAG hLift₁).S ≃ (prop10G2.canDAG hLift₂).S) :
    Nonempty
      ((relabelVis (Equiv.sumCongr (Equiv.refl (Fin 3)) eS₁) prop10Dag2).toCausalGraph.NonVisIso
        (relabelVis (Equiv.sumCongr (Equiv.refl (Fin 3)) eS.symm)
          (promoteSelWithNoise (prop10G2.canDAG hLift₂))).toCausalGraph) := by
  classical
  have hEmpty2 : IsEmpty prop10G2.SpecialEdgeType :=
    ⟨fun x ↦ prop10_no_spec prop10G2 rfl (fun _ _ h ↦ False.elim h) x.1.1 x.1.2 x.2⟩
  have hm01 : ({0, 1} : Set (Fin 3)) ∈ prop10G2.margSys.nonemptyMaxFaces := by
    rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
    refine ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, .inl rfl, .rfl⟩),
      fun C hC hsub ↦ ?_⟩, ⟨0, by simp⟩⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨D, rfl | rfl, hCD⟩
    · exact Set.empty_subset _
    · exact hCD
    · exact absurd (hCD (hsub (by simp)) : (0 : Fin 3) ∈ ({2} : Set (Fin 3))) (by decide)
  have hm2 : ({2} : Set (Fin 3)) ∈ prop10G2.margSys.nonemptyMaxFaces := by
    rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
    refine ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, .inr rfl, .rfl⟩),
      fun C hC hsub ↦ ?_⟩, ⟨2, rfl⟩⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨D, rfl | rfl, hCD⟩
    · exact Set.empty_subset _
    · exact absurd (hCD (hsub rfl) : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3))) (by decide)
    · exact hCD
  have hmCases (A : prop10G2.MargFaceType) :
      A = ⟨{0, 1}, hm01⟩ ∨ A = ⟨{2}, hm2⟩ := by
    rcases IndependenceSystem.mem_ofGenerator_iff.mp
      (IndependenceSystem.mem_maximalFaces_iff.mp
        (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).1).1 with
        h0 | ⟨D, rfl | rfl, hSub⟩
    · exact absurd h0 (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).2.ne_empty
    · refine .inl (Subtype.ext (Set.Subset.antisymm hSub
        ((IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).1).2
          (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{0, 1}, .inl rfl, .rfl⟩)) hSub)))
    · refine .inr (Subtype.ext (Set.Subset.antisymm hSub
        ((IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp A.2).1).2
          (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, .inr rfl, .rfl⟩)) hSub)))
  have hsEq : eS (eS₁ ()) = .inr ⟨{2}, by
      rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
      refine ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, rfl, .rfl⟩),
        fun C hC _ ↦ ?_⟩, ⟨2, rfl⟩⟩
      rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨_, rfl, hsub⟩
      · exact Set.empty_subset _
      · exact hsub⟩ := by
    rcases eS (eS₁ ()) with sp | B
    · exact (hEmpty2.false sp).elim
    · refine congrArg Sum.inr (Subtype.ext ?_)
      rcases IndependenceSystem.mem_ofGenerator_iff.mp
        (IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).1 with h0 | ⟨_, rfl, hsub⟩
      · exact absurd h0 (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).2.ne_empty
      · refine Set.Subset.antisymm hsub ((IndependenceSystem.mem_maximalFaces_iff.mp
          (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).2
          (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, rfl, .rfl⟩)) hsub)
  have hSUniq2 (s : (prop10G2.canDAG hLift₂).S) : s = eS (eS₁ ()) := by
    rw [← eS.apply_symm_apply s, ← eS₁.apply_symm_apply (eS.symm s)]
  have h012 : (CausalVertex.marg (.inr ⟨{0, 1}, hm01⟩) : (prop10G2.canDAG hLift₂).Vertex) ≠
      .marg (.inr ⟨{2}, hm2⟩) := fun h ↦ by
    have hs : ({0, 1} : Set (Fin 3)) = {2} :=
      congrArg Subtype.val (Sum.inr.inj (CausalVertex.marg.inj h))
    have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hs ▸ (by simp)
    exact absurd h0 (by decide)
  have hAdj2 (u₀ w₀ : (prop10G2.canDAG hLift₂).Vertex) :
      (prop10G2.canDAG hLift₂).graph.Adj u₀ w₀ ↔
        (u₀ = .vis 2 ∧ w₀ = .sel (eS (eS₁ ()))) ∨
        (u₀ = .marg (.inr ⟨{0, 1}, hm01⟩) ∧ (w₀ = .vis 0 ∨ w₀ = .vis 1)) ∨
        (u₀ = .marg (.inr ⟨{2}, hm2⟩) ∧ w₀ = .vis 2) := by
    rcases u₀ with a | (sp | A) | (sp | B) <;> rcases w₀ with b | (sp' | A') | (sp' | B')
    all_goals try exact (hEmpty2.false sp).elim
    all_goals try exact (hEmpty2.false sp').elim
    · refine ⟨fun h ↦ False.elim (prop10G2.isOrdinaryEdge_iff.mp h).1, fun h ↦ ?_⟩
      rcases h with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> [cases h1; cases h0; cases h0]
    · refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> [cases h1; cases h0; cases h0]
    · have hB2 : B'.1 = {2} := congrArg Subtype.val (Sum.inr.inj ((hSUniq2 (.inr B')).trans hsEq))
      refine ⟨fun ha ↦ .inl ⟨?_, ?_⟩, fun h ↦ ?_⟩
      · change a ∈ B'.1 at ha; rw [hB2] at ha; rcases ha with rfl; rfl
      · exact congrArg CausalVertex.sel (hSUniq2 _)
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          [(cases h0; change (2 : Fin 3) ∈ B'.1; rw [hB2]; rfl); cases h0; cases h0]
    · refine ⟨fun hb ↦ ?_, fun h ↦ ?_⟩
      · change b ∈ A.1 at hb
        rcases hmCases A with rfl | rfl
        · rcases hb with rfl | rfl <;>
            [exact .inr (.inl ⟨rfl, .inl rfl⟩); exact .inr (.inl ⟨rfl, .inr rfl⟩)]
        · rcases hb with rfl; exact .inr (.inr ⟨rfl, rfl⟩)
      · rcases h with ⟨h0, _⟩ | ⟨h0, hb⟩ | ⟨h0, hb⟩ <;>
          [cases h0;
            (cases h0; rcases hb with hb | hb <;> cases hb <;> [exact .inl rfl; exact .inr rfl]);
            (cases h0; cases hb; exact rfl)]
    · refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        [cases h0; (rcases hb with hb | hb <;> cases hb); cases hb]
    · refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        [cases h0; (rcases hb with hb | hb <;> cases hb); cases hb]
    all_goals
      refine ⟨False.elim, fun h ↦ ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  let eqM : Fin 3 ≃ (prop10G2.canDAG hLift₂).M ⊕ (prop10G2.canDAG hLift₂).S :=
    { toFun := fun
        | 0 => .inl (.inr ⟨{0, 1}, hm01⟩)
        | 1 => .inl (.inr ⟨{2}, hm2⟩)
        | 2 => .inr (eS (eS₁ ()))
      invFun := fun
        | .inl (.inl sp) => (hEmpty2.false sp).elim
        | .inl (.inr A) => if (0 : Fin 3) ∈ A.1 then 0 else 1
        | .inr _ => 2
      left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun x ↦ by
        rcases x with (sp | A) | s
        · exact (hEmpty2.false sp).elim
        · rcases hmCases A with rfl | rfl <;> simp
        · exact congrArg Sum.inr (hSUniq2 s).symm }
  refine ⟨{ equivM := eqM, equivS := Equiv.refl _, adj_iff := ?_ }⟩
  intro u w
  rcases u with (a | s) | m | p <;> rcases w with (b | s') | m' | p' <;>
    try exact p.elim
  all_goals try exact p'.elim
  · change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.vis (.inl a)) (.vis (.inl b)) ↔
      prop10Dag2.graph.Adj (.vis (.inl a)) (.vis (.inl b))
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
    · cases hu
    · cases hu; cases hw; rw [hAdj2] at hadj
      rcases hadj with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> [cases h1; cases h0; cases h0]
  · obtain rfl : s' = eS₁ () := by rw [← eS₁.apply_symm_apply s']
    change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.vis (.inl a)) (.vis (.inr (eS (eS₁ ())))) ↔
      prop10Dag2.graph.Adj (.vis (.inl a)) (.vis (.inr (eS₁.symm (eS₁ ()))))
    rw [eS₁.symm_apply_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
      · cases hu
      · cases hu; cases hw; rw [hAdj2] at hadj
        rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
        trivial
    · rcases fin3_cases10 a with rfl | rfl | rfl <;> simp [prop10Dag2] at h
      exact .inr ⟨.vis 2, .sel (eS (eS₁ ())), rfl, rfl, (hAdj2 _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
  · change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.vis (.inl a)) (.marg (eqM m')) ↔
      prop10Dag2.graph.Adj (.vis (.inl a)) (.marg m')
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
    · cases hu
    · cases hu; rcases fin3_cases10 m' with rfl | rfl | rfl <;> cases hw <;>
        (rw [hAdj2] at hadj
         rcases hadj with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> [cases h1; cases h0; cases h0])
  · obtain rfl : s = eS₁ () := by rw [← eS₁.apply_symm_apply s]
    change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.vis (.inr (eS (eS₁ ())))) (.vis (.inl b)) ↔
      prop10Dag2.graph.Adj (.vis (.inr (eS₁.symm (eS₁ ())))) (.vis (.inl b))
    rw [eS₁.symm_apply_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, _, hadj⟩
    · cases hu
    · cases hu; rw [hAdj2] at hadj
      rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  · change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.vis (.inr (eS s))) (.vis (.inr (eS s'))) ↔
      prop10Dag2.graph.Adj (.vis (.inr (eS₁.symm s))) (.vis (.inr (eS₁.symm s')))
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, _, hadj⟩
    · cases hu
    · cases hu; rw [hAdj2] at hadj
      rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  · change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.vis (.inr (eS s))) (.marg (eqM m')) ↔
      prop10Dag2.graph.Adj (.vis (.inr (eS₁.symm s))) (.marg m')
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, _, hadj⟩
    · cases hu
    · cases hu; rw [hAdj2] at hadj
      rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0
  · change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.marg (eqM m)) (.vis (.inl b)) ↔
      prop10Dag2.graph.Adj (.marg m) (.vis (.inl b))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨s₀, _, hw⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
      · cases hw
      · cases hw; rcases fin3_cases10 m with rfl | rfl | rfl <;> cases hu
        · rw [hAdj2] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨h0, _⟩
          · cases h0
          · rcases hb with hb | hb <;> cases hb <;> trivial
          · exact absurd h0 h012
        · rw [hAdj2] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hb⟩
          · cases h0
          · exact absurd h0 h012.symm
          · cases hb; trivial
    · rcases fin3_cases10 m with rfl | rfl | rfl <;>
        rcases fin3_cases10 b with rfl | rfl | rfl <;>
        simp [prop10Dag2] at h
      · exact .inr ⟨_, _, rfl, rfl, (hAdj2 _ _).mpr (.inr (.inl ⟨rfl, .inl rfl⟩))⟩
      · exact .inr ⟨_, _, rfl, rfl, (hAdj2 _ _).mpr (.inr (.inl ⟨rfl, .inr rfl⟩))⟩
      · exact .inr ⟨_, _, rfl, rfl, (hAdj2 _ _).mpr (.inr (.inr ⟨rfl, rfl⟩))⟩
  · obtain rfl : s' = eS₁ () := by rw [← eS₁.apply_symm_apply s']
    change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.marg (eqM m)) (.vis (.inr (eS (eS₁ ())))) ↔
      prop10Dag2.graph.Adj (.marg m) (.vis (.inr (eS₁.symm (eS₁ ()))))
    rw [eS₁.symm_apply_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨s₀, hu, _⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
      · rcases fin3_cases10 m with rfl | rfl | rfl
        · simp [eqM] at hu
        · simp [eqM] at hu
        · trivial
      · rcases fin3_cases10 m with rfl | rfl | rfl <;> cases hu
        · cases hw; rw [hAdj2] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
            [cases h0; (rcases h1 with h1 | h1 <;> cases h1); cases h1]
        · cases hw; rw [hAdj2] at hadj
          rcases hadj with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
            [cases h0; (rcases h1 with h1 | h1 <;> cases h1); cases h1]
    · rcases fin3_cases10 m with rfl | rfl | rfl <;> simp [prop10Dag2] at h
      exact .inl ⟨eS (eS₁ ()), rfl, rfl⟩
  · change (promoteSelWithNoise (prop10G2.canDAG hLift₂)).graph.Adj
        (.marg (eqM m)) (.marg (eqM m')) ↔
      prop10Dag2.graph.Adj (.marg m) (.marg m')
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    rcases h with ⟨s₀, _, hw⟩ | ⟨u₀, w₀, hu, hw, hadj⟩
    · cases hw
    · rcases fin3_cases10 m' with rfl | rfl | rfl <;> cases hw <;>
        (rcases fin3_cases10 m with rfl | rfl | rfl <;> cases hu <;>
          (rw [hAdj2] at hadj
           rcases hadj with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
             [cases h0; (rcases h1 with h1 | h1 <;> cases h1); cases h1]))

/-- Unconditional `Fin 3` joint-hypothesis witness for sharp repaired Proposition 10
(`SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv` and `SmDG.obsEquiv_of_promote_slp_obsEquiv`)
on two distinct liftable smDGs with nonempty selected vertex set (`card S = 1`). -/
theorem prop10_repaired_fin3_witness :
    ∃ (G₁ G₂ : SmDG (Fin 3)) (hLift₁ : G₁.IsLiftable) (hLift₂ : G₂.IsLiftable)
      (eS : (G₁.canDAG hLift₁).S ≃ (G₂.canDAG hLift₂).S),
      G₁ ≠ G₂ ∧ 0 < Fintype.card (G₁.canDAG hLift₁).S ∧
      (∀ (β : Fin 3 ⊕ (G₁.canDAG hLift₁).S → Type v) [∀ x, Fintype (β x)],
        SmDG.ObsEquiv
          (slp (promoteSelWithNoise (G₁.canDAG hLift₁)))
          (relabelSmDG (Equiv.sumCongr (Equiv.refl (Fin 3)) eS.symm)
            (slp (promoteSelWithNoise (G₂.canDAG hLift₂))))
          (isLiftable_slp _) (relabelSmDG_isLiftable _ (isLiftable_slp _)) β) ∧
      (∀ (α : Fin 3 → Type v) [∀ a, Fintype (α a)], SmDG.ObsEquiv G₁ G₂ hLift₁ hLift₂ α) := by
  let G₁ := prop10G1; let G₂ := prop10G2
  have hNe : G₁ ≠ G₂ := fun h ↦ by
    have : G₁.dirGraph.Adj 0 1 := ⟨rfl, rfl⟩
    rw [h] at this; exact this
  have hLift₁ : G₁.IsLiftable := by
    rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic, Digraph.isAcyclic_iff]
    intro v h
    have hstep : ∀ {a b : Fin 3},
        Relation.TransGen ({ Adj := G₁.IsOrdinaryEdge } : Digraph (Fin 3)).Adj a b →
        a = 0 ∧ b = 1 := by
      intro a b hab
      induction hab with
      | single h1 => exact (G₁.isOrdinaryEdge_iff.mp h1).1
      | tail _ h2 ih =>
        have h0 := (G₁.isOrdinaryEdge_iff.mp h2).1.1
        exact absurd (ih.2.symm.trans h0) (by decide)
    rcases hstep h with ⟨h0, h1⟩
    exact absurd (h0.symm.trans h1) (by decide)
  have hLift₂ : G₂.IsLiftable := by
    rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic, Digraph.isAcyclic_iff]
    intro v h
    cases h with
    | single h1 => exact False.elim (G₂.isOrdinaryEdge_iff.mp h1).1
    | tail _ h2 => exact False.elim (G₂.isOrdinaryEdge_iff.mp h2).1
  have hEmpty1 : IsEmpty G₁.SpecialEdgeType :=
    ⟨fun x ↦ prop10_no_spec G₁ rfl (fun _ _ h ↦ h) x.1.1 x.1.2 x.2⟩
  have hEmpty2 : IsEmpty G₂.SpecialEdgeType :=
    ⟨fun x ↦ prop10_no_spec G₂ rfl (fun _ _ h ↦ False.elim h) x.1.1 x.1.2 x.2⟩
  have h2sel : ({2} : Set (Fin 3)) ∈ G₁.selSys.nonemptyMaxFaces := by
    rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
    refine ⟨⟨IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, rfl, .rfl⟩),
      fun C hC _ ↦ ?_⟩, ⟨2, rfl⟩⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hC with rfl | ⟨_, rfl, hsub⟩
    · exact Set.empty_subset _
    · exact hsub
  let eS₁ : Unit ≃ (G₁.canDAG hLift₁).S :=
    { toFun := fun _ ↦ .inr ⟨{2}, h2sel⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with sp | B
        · exact (hEmpty1.false sp).elim
        · refine congrArg Sum.inr (Subtype.ext ?_)
          rcases IndependenceSystem.mem_ofGenerator_iff.mp
            (IndependenceSystem.mem_maximalFaces_iff.mp
              (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).1 with h0 | ⟨_, rfl, hs⟩
          · exact absurd h0 (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).2.ne_empty
          · exact (Set.Subset.antisymm hs ((IndependenceSystem.mem_maximalFaces_iff.mp
              (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp B.2).1).2
              (IndependenceSystem.mem_ofGenerator_iff.mpr (.inr ⟨{2}, rfl, .rfl⟩)) hs)).symm }
  let eS : (G₁.canDAG hLift₁).S ≃ (G₂.canDAG hLift₂).S :=
    { toFun := fun
        | .inl sp => (hEmpty1.false sp).elim
        | .inr B => .inr ⟨B.1, B.2⟩
      invFun := fun
        | .inl sp => (hEmpty2.false sp).elim
        | .inr B => .inr ⟨B.1, B.2⟩
      left_inv := fun | .inl sp => (hEmpty1.false sp).elim | .inr _ => rfl
      right_inv := fun | .inl sp => (hEmpty2.false sp).elim | .inr _ => rfl }
  have hCard : 0 < Fintype.card (G₁.canDAG hLift₁).S :=
    Fintype.card_pos_iff.mpr ⟨.inr ⟨{2}, h2sel⟩⟩
  have hProm : ∀ (β : Fin 3 ⊕ (G₁.canDAG hLift₁).S → Type v) [∀ x, Fintype (β x)],
      Papers.arxiv_2509_20433.ObsEquiv (promoteSelWithNoise (G₁.canDAG hLift₁))
        (relabelVis (Equiv.sumCongr (Equiv.refl (Fin 3)) eS.symm)
          (promoteSelWithNoise (G₂.canDAG hLift₂))) β := by
    intro β _
    let eV := Equiv.sumCongr (Equiv.refl (Fin 3)) eS₁
    have hi1 := obsEquiv_iff.mp
      (obsEquiv_of_nonVisIso (prop10_prom_iso1 hLift₁ eS₁).some β)
    have hD := obsEquiv_iff.mp
      (relabelVis_obsEquiv eV (prop10_dag1_obsEquiv_dag2 (fun a ↦ β (eV a))))
    have hi2 := obsEquiv_iff.mp
      (obsEquiv_of_nonVisIso (prop10_prom_iso2 hLift₂ eS₁ eS).some β)
    exact obsEquiv_iff.mpr (hi1.symm.trans (hD.trans hi2))
  refine ⟨G₁, G₂, hLift₁, hLift₂, eS, hNe, hCard, fun β _ ↦ ?_,
    fun α _ ↦ SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv hLift₁ hLift₂ eS α hProm⟩
  let e := Equiv.sumCongr (Equiv.refl (Fin 3)) eS.symm
  let D₁ := promoteSelWithNoise (G₁.canDAG hLift₁)
  let D₂ := promoteSelWithNoise (G₂.canDAG hLift₂)
  have h1 := obsEquiv_iff.mp (obsAndDoEquiv_canDAG_slp_lift D₁ (isLiftable_slp D₁) β).obsEquiv
  have hP := obsEquiv_iff.mp (hProm β)
  have h2 := obsEquiv_iff.mp (relabelVis_obsEquiv e
    (obsAndDoEquiv_canDAG_slp_lift D₂ (isLiftable_slp D₂) (fun a ↦ β (e a))).obsEquiv)
  have hIso := obsEquiv_iff.mp (obsEquiv_of_nonVisIso
    (relabelSmDG_canDAG_nonVisIso e (slp D₂) (isLiftable_slp D₂)).some β)
  exact SmDG.obsEquiv_iff.mpr (obsEquiv_iff.mpr (h1.symm.trans (hP.trans (h2.trans hIso.symm))))

end Papers.arxiv_2509_20433
