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

public import Papers.arxiv_2503_09087.Basic
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basic

import Mathlib.Tactic.Ring

/-!
# Graph Homology and the Balancing Lemma

This module formalizes integral `1`-chains `C_1(G, ℤ)`, vertex and dart degrees, the first
homology group `H_1(G, ℤ)` (`D:homology`), walk abelianizations `P^{ab}`, and the vertex
balancing lemma (`L:balancing`).

## Main declarations

- `Chain1`, `dartChain`, `dartDeg`, `chainEquivOrient`, `vertexDeg`, `orientOutDeg`,
  `orientInDeg`, `H1`: integral `1`-chains, dart/vertex degrees, and `H_1(G, ℤ)`.
- `pathAb`, `pathAb_mem_H1_of_closed`, `vertexDeg_pathAb`, `vertexDeg_pathAb_start`,
  `vertexDeg_pathAb_end`, `vertexDeg_pathAb_of_ne`: walk abelianizations and balancing
  (`L:balancing`).

## Source correspondence

- `DCC-arxiv.tex`, Section 1 (`L145--151`), `D:homology` (`L148--151`).
- `DCC-arxiv.tex`, Section 3 (`L:balancing` at `L254--256`).
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2503_09087

universe u v

/-! ### Integral 1-Chains, Degrees, and Homology -/

section Homology

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Integral `1`-chains `C_1(G, ℤ)`, represented as finitely supported `ℤ`-valued functions on
`canonOrient G`. -/
abbrev Chain1 : Type _ :=
  canonOrient G →₀ ℤ

/-- Elementary `1`-chain corresponding to a Serre dart `d` (`1 · d⁻¹ = -1 · d`). -/
noncomputable def dartChain (d : G.toSerreGraph.E) : Chain1 G :=
  if hd : d.2 = true then Finsupp.single ⟨d, hd⟩ 1
  else -Finsupp.single ⟨G.toSerreGraph.rev d,
    by simp [Bool.eq_false_of_not_eq_true hd]⟩ 1

@[simp] theorem dartChain_pos (e : G.edgeSet) :
    dartChain G (e, true) = Finsupp.single ⟨(e, true), rfl⟩ 1 := by
  simp [dartChain]

@[simp] theorem dartChain_neg (e : G.edgeSet) :
    dartChain G (e, false) = -Finsupp.single ⟨(e, true), rfl⟩ 1 := by
  simp [dartChain]

theorem dartChain_rev (d : G.toSerreGraph.E) :
    dartChain G (G.toSerreGraph.rev d) = -dartChain G d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp

/-- Degree `deg_α(e)` of a `1`-chain `α` along an arbitrary Serre dart `e ∈ E(G)`. -/
noncomputable def dartDeg (c : Chain1 G) (d : G.toSerreGraph.E) : ℤ :=
  if hd : d.2 = true then c ⟨d, hd⟩
  else -c ⟨G.toSerreGraph.rev d, by simp [Bool.eq_false_of_not_eq_true hd]⟩

@[simp] theorem dartDeg_pos (c : Chain1 G) (e : canonOrient G) :
    dartDeg G c e.1 = c e := by
  have he : e.1.2 = true := e.2
  simp [dartDeg, he]

theorem dartDeg_rev (c : Chain1 G) (d : G.toSerreGraph.E) :
    dartDeg G c (G.toSerreGraph.rev d) = -dartDeg G c d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartDeg]

@[simp] theorem dartDeg_zero (d : G.toSerreGraph.E) :
    dartDeg G (0 : Chain1 G) d = 0 := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartDeg]

@[simp] theorem dartDeg_add (c₁ c₂ : Chain1 G) (d : G.toSerreGraph.E) :
    dartDeg G (c₁ + c₂) d = dartDeg G c₁ d + dartDeg G c₂ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartDeg]; ring

@[simp] theorem dartDeg_sub (c₁ c₂ : Chain1 G) (d : G.toSerreGraph.E) :
    dartDeg G (c₁ - c₂) d = dartDeg G c₁ d - dartDeg G c₂ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartDeg]; ring

@[simp] theorem dartDeg_neg (c : Chain1 G) (d : G.toSerreGraph.E) :
    dartDeg G (-c) d = -dartDeg G c d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartDeg]

@[simp] theorem dartDeg_smul (k : ℤ) (c : Chain1 G) (d : G.toSerreGraph.E) :
    dartDeg G (k • c) d = k * dartDeg G c d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartDeg]

@[simp] theorem dartDeg_dartChain_self (d : G.toSerreGraph.E) :
    dartDeg G (dartChain G d) d = 1 := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartDeg]

theorem dartDeg_dartChain_rev (d : G.toSerreGraph.E) :
    dartDeg G (dartChain G d) (G.toSerreGraph.rev d) = -1 := by
  rw [dartDeg_rev, dartDeg_dartChain_self]

theorem dartDeg_dartChain_of_ne {d₁ d₂ : G.toSerreGraph.E}
    (h1 : d₂ ≠ d₁) (h2 : d₂ ≠ G.toSerreGraph.rev d₁) :
    dartDeg G (dartChain G d₁) d₂ = 0 := by
  classical
  obtain ⟨e₁, b₁⟩ := d₁
  obtain ⟨e₂, b₂⟩ := d₂
  have hne : e₂ ≠ e₁ := by
    intro h
    subst h
    cases b₁ <;> cases b₂ <;> simp_all
  have hne_sub : (⟨(e₂, true), rfl⟩ : canonOrient G) ≠ ⟨(e₁, true), rfl⟩ := by
    intro h
    exact hne (congrArg (fun x : canonOrient G ↦ x.1.1) h)
  cases b₁ <;> cases b₂ <;> simp [dartChain, dartDeg, hne_sub.symm]

theorem ext_dartDeg {c₁ c₂ : Chain1 G} (h : ∀ d, dartDeg G c₁ d = dartDeg G c₂ d) :
    c₁ = c₂ := by
  ext e
  simpa only [dartDeg_pos] using h e.1

/-- Linear equivalence between `Chain1 G` and `(O →₀ ℤ)` for any Serre orientation `O` of `G`. -/
noncomputable def chainEquivOrient (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) : Chain1 G ≃ₗ[ℤ] (O →₀ ℤ) := by
  classical
  let toCanon := orientToCanon G O hO
  let fwd : Chain1 G →ₗ[ℤ] (O →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun e : canonOrient G ↦
      if e.1 ∈ O then Finsupp.single (toCanon.symm e) (1 : ℤ)
      else -Finsupp.single (toCanon.symm e) 1
  let inv : (O →₀ ℤ) →ₗ[ℤ] Chain1 G :=
    Finsupp.linearCombination ℤ fun d : O ↦ dartChain G d.1
  refine LinearEquiv.ofLinearMap fwd inv ?_ ?_
  · apply Finsupp.lhom_ext
    intro d r
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, inv, fwd,
      Finsupp.linearCombination_single, map_smul]
    by_cases hd2 : d.1.2 = true
    · have heO : (⟨d.1, hd2⟩ : canonOrient G).1 ∈ O := d.2
      have hsymm : toCanon.symm ⟨d.1, hd2⟩ = d := by
        apply Subtype.ext
        rw [orientToCanon_symm_val_of_mem G hO heO]
      simp [dartChain, hd2, heO, hsymm]
    · have hd_false : d.1.2 = false := Bool.eq_false_of_not_eq_true hd2
      have hrev_eq : G.toSerreGraph.rev d.1 = (d.1.1, true) := by simp [hd_false]
      have hnot_raw : G.toSerreGraph.rev d.1 ∉ O :=
        TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem G.toSerreGraph hO d.1 d.2
      have hnot' : (d.1.1, true) ∉ O := by rw [← hrev_eq]; exact hnot_raw
      have hsymm' : toCanon.symm ⟨(d.1.1, true), rfl⟩ = d := by
        apply Subtype.ext
        rw [orientToCanon_symm_val_of_notMem G hO hnot']
        calc G.toSerreGraph.rev (d.1.1, true) = (d.1.1, false) := by simp
          _ = d.1 := Prod.ext rfl hd_false.symm
      simp [dartChain, hd2, hnot', hsymm']
  · apply Finsupp.lhom_ext
    intro e r
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, inv, fwd,
      Finsupp.linearCombination_single, map_smul]
    have he2 : e.1.2 = true := e.2
    by_cases heO : e.1 ∈ O
    · have hval : (toCanon.symm e).1 = e.1 := orientToCanon_symm_val_of_mem G hO heO
      simp [heO, hval, dartChain, he2]
    · have hval : (toCanon.symm e).1 = G.toSerreGraph.rev e.1 :=
        orientToCanon_symm_val_of_notMem G hO heO
      have he_sub : (⟨(e.1.1, true), rfl⟩ : canonOrient G) = e :=
        Subtype.ext (Prod.ext rfl he2.symm)
      simp [heO, hval, dartChain, he2, he_sub]

private theorem chainEquivOrient_symm_apply (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) (c' : O →₀ ℤ) :
    (chainEquivOrient G O hO).symm c' =
      Finsupp.linearCombination ℤ (fun d : O ↦ dartChain G d.1) c' := by
  rw [chainEquivOrient]; rfl

@[simp] theorem chainEquivOrient_apply (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) (c : Chain1 G) (d : O) :
    chainEquivOrient G O hO c d = dartDeg G c d.1 := by
  classical
  let c' := chainEquivOrient G O hO c
  have hc : c = (chainEquivOrient G O hO).symm c' :=
    ((chainEquivOrient G O hO).symm_apply_apply c).symm
  suffices h : ∀ (x : O →₀ ℤ),
      x d = dartDeg G ((chainEquivOrient G O hO).symm x) d.1 by
    simpa [c', ← hc] using h c'
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single d₁ r =>
    rw [chainEquivOrient_symm_apply, Finsupp.linearCombination_single, dartDeg_smul]
    by_cases hd : d₁ = d
    · subst hd; simp
    · have hne1 : d.1 ≠ d₁.1 := fun h ↦ hd (Subtype.ext h.symm)
      have hne2 : d.1 ≠ G.toSerreGraph.rev d₁.1 := fun h ↦
        TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem G.toSerreGraph hO d₁.1 d₁.2
          (h ▸ d.2)
      rw [dartDeg_dartChain_of_ne G hne1 hne2, mul_zero, Finsupp.single_eq_of_ne (Ne.symm hd)]

/-- Net vertex degree `deg_α(v)` of a `1`-chain `α` at vertex `v` (`D:homology` / `L145`). -/
noncomputable def vertexDeg (c : Chain1 G) (v : G.toSerreGraph.V) : ℤ :=
  -(G.toSerreGraph.integralCycleBoundary (canonOrient G) c) v

theorem vertexDeg_def (c : Chain1 G) (v : G.toSerreGraph.V) :
    vertexDeg G c v = -(G.toSerreGraph.integralCycleBoundary (canonOrient G) c) v := by
  rw [vertexDeg]

@[simp] theorem vertexDeg_zero (v : G.toSerreGraph.V) :
    vertexDeg G (0 : Chain1 G) v = 0 := by
  simp [vertexDeg]

@[simp] theorem vertexDeg_add (c₁ c₂ : Chain1 G) (v : G.toSerreGraph.V) :
    vertexDeg G (c₁ + c₂) v = vertexDeg G c₁ v + vertexDeg G c₂ v := by
  simp only [vertexDeg, map_add, Finsupp.coe_add, Pi.add_apply]
  ring

@[simp] theorem vertexDeg_neg (c : Chain1 G) (v : G.toSerreGraph.V) :
    vertexDeg G (-c) v = -vertexDeg G c v := by
  simp [vertexDeg]

@[simp] theorem vertexDeg_sub (c₁ c₂ : Chain1 G) (v : G.toSerreGraph.V) :
    vertexDeg G (c₁ - c₂) v = vertexDeg G c₁ v - vertexDeg G c₂ v := by
  simp only [vertexDeg, map_sub, Finsupp.coe_sub, Pi.sub_apply]
  ring

@[simp] theorem vertexDeg_smul (k : ℤ) (c : Chain1 G) (v : G.toSerreGraph.V) :
    vertexDeg G (k • c) v = k * vertexDeg G c v := by
  simp [vertexDeg]

private theorem vertexDeg_dartChain_pos_src {e : G.edgeSet}
    (h : G.toSerreGraph.src (e, true) ≠ G.toSerreGraph.tgt (e, true)) :
    vertexDeg G (dartChain G (e, true)) (G.toSerreGraph.src (e, true)) = 1 := by
  classical
  rw [dartChain_pos, vertexDeg]
  change -(G.toSerreGraph.incidenceBoundary (canonOrient G) ℤ
    (Finsupp.single ⟨(e, true), rfl⟩ 1)) (G.toSerreGraph.src (e, true)) = 1
  rw [TauCeti.SerreGraph.incidenceBoundary_single]
  simp only [one_smul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h]
  ring

private theorem vertexDeg_dartChain_pos_tgt {e : G.edgeSet}
    (h : G.toSerreGraph.src (e, true) ≠ G.toSerreGraph.tgt (e, true)) :
    vertexDeg G (dartChain G (e, true)) (G.toSerreGraph.tgt (e, true)) = -1 := by
  classical
  rw [dartChain_pos, vertexDeg]
  change -(G.toSerreGraph.incidenceBoundary (canonOrient G) ℤ
    (Finsupp.single ⟨(e, true), rfl⟩ 1)) (G.toSerreGraph.tgt (e, true)) = -1
  rw [TauCeti.SerreGraph.incidenceBoundary_single]
  simp only [one_smul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h.symm]
  ring

private theorem vertexDeg_dartChain_pos_of_ne {e : G.edgeSet} {v : G.toSerreGraph.V}
    (hs : G.toSerreGraph.src (e, true) ≠ v) (ht : G.toSerreGraph.tgt (e, true) ≠ v) :
    vertexDeg G (dartChain G (e, true)) v = 0 := by
  classical
  rw [dartChain_pos, vertexDeg]
  change -(G.toSerreGraph.incidenceBoundary (canonOrient G) ℤ
    (Finsupp.single ⟨(e, true), rfl⟩ 1)) v = 0
  rw [TauCeti.SerreGraph.incidenceBoundary_single]
  simp only [one_smul, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_eq_of_ne ht.symm, Finsupp.single_eq_of_ne hs.symm, sub_self, neg_zero]

theorem vertexDeg_dartChain_of_src_eq_tgt {d : G.toSerreGraph.E}
    (h : G.toSerreGraph.src d = G.toSerreGraph.tgt d) (v : G.toSerreGraph.V) :
    vertexDeg G (dartChain G d) v = 0 := by
  obtain ⟨e, b⟩ := d
  cases b
  · rw [dartChain_neg, vertexDeg_neg, vertexDeg]
    change -(-(G.toSerreGraph.incidenceBoundary (canonOrient G) ℤ
      (Finsupp.single ⟨(e, true), rfl⟩ 1)) v) = 0
    rw [TauCeti.SerreGraph.incidenceBoundary_single]
    simp only [one_smul, Finsupp.coe_sub, Pi.sub_apply]
    have h1 : G.toSerreGraph.src (e, true) = G.toSerreGraph.tgt (e, true) := by
      simpa using h.symm
    rw [h1, sub_self, neg_zero, neg_zero]
  · rw [dartChain_pos, vertexDeg]
    change -(G.toSerreGraph.incidenceBoundary (canonOrient G) ℤ
      (Finsupp.single ⟨(e, true), rfl⟩ 1)) v = 0
    rw [TauCeti.SerreGraph.incidenceBoundary_single]
    simp only [one_smul, Finsupp.coe_sub, Pi.sub_apply]
    rw [h, sub_self, neg_zero]

theorem vertexDeg_dartChain_src_of_ne {d : G.toSerreGraph.E}
    (h : G.toSerreGraph.src d ≠ G.toSerreGraph.tgt d) :
    vertexDeg G (dartChain G d) (G.toSerreGraph.src d) = 1 := by
  obtain ⟨e, b⟩ := d
  cases b
  · have h' : G.toSerreGraph.src (e, true) ≠ G.toSerreGraph.tgt (e, true) := by
      simpa [TauCeti.SerreGraph.src_rev, TauCeti.SerreGraph.tgt_rev] using h.symm
    have hsrc : G.toSerreGraph.src (e, false) = G.toSerreGraph.tgt (e, true) := by
      simp
    rw [dartChain_neg, vertexDeg_neg, hsrc, ← dartChain_pos, vertexDeg_dartChain_pos_tgt G h']
    ring
  · exact vertexDeg_dartChain_pos_src G h

theorem vertexDeg_dartChain_tgt_of_ne {d : G.toSerreGraph.E}
    (h : G.toSerreGraph.src d ≠ G.toSerreGraph.tgt d) :
    vertexDeg G (dartChain G d) (G.toSerreGraph.tgt d) = -1 := by
  obtain ⟨e, b⟩ := d
  cases b
  · have h' : G.toSerreGraph.src (e, true) ≠ G.toSerreGraph.tgt (e, true) := by
      simpa [TauCeti.SerreGraph.src_rev, TauCeti.SerreGraph.tgt_rev] using h.symm
    have htgt : G.toSerreGraph.tgt (e, false) = G.toSerreGraph.src (e, true) := by
      simp
    rw [dartChain_neg, vertexDeg_neg, htgt, ← dartChain_pos, vertexDeg_dartChain_pos_src G h']
  · exact vertexDeg_dartChain_pos_tgt G h

theorem vertexDeg_dartChain_of_ne {d : G.toSerreGraph.E} {v : G.toSerreGraph.V}
    (hs : G.toSerreGraph.src d ≠ v) (ht : G.toSerreGraph.tgt d ≠ v) :
    vertexDeg G (dartChain G d) v = 0 := by
  obtain ⟨e, b⟩ := d
  cases b
  · have h1 : G.toSerreGraph.tgt (e, true) ≠ v := by simpa using hs
    have h2 : G.toSerreGraph.src (e, true) ≠ v := by simpa using ht
    rw [dartChain_neg, vertexDeg_neg, ← dartChain_pos, vertexDeg_dartChain_pos_of_ne G h2 h1,
      neg_zero]
  · exact vertexDeg_dartChain_pos_of_ne G hs ht

/-- Directed out-degree `deg^+_{o, α}(v)` of `α` at `v` with respect to an orientation `O`. -/
noncomputable def orientOutDeg (O : Set G.toSerreGraph.E) (hO : G.toSerreGraph.IsOrientation O)
    (c : Chain1 G) (v : G.toSerreGraph.V) : ℤ := by
  classical
  exact (chainEquivOrient G O hO c).sum fun d val ↦
    if G.toSerreGraph.src d.1 = v then val else 0

/-- Directed in-degree `deg^-_{o, α}(v)` of `α` at `v` with respect to an orientation `O`. -/
noncomputable def orientInDeg (O : Set G.toSerreGraph.E) (hO : G.toSerreGraph.IsOrientation O)
    (c : Chain1 G) (v : G.toSerreGraph.V) : ℤ := by
  classical
  exact (chainEquivOrient G O hO c).sum fun d val ↦
    if G.toSerreGraph.tgt d.1 = v then val else 0

theorem orientOutDeg_def (O : Set G.toSerreGraph.E) (hO : G.toSerreGraph.IsOrientation O)
    (c : Chain1 G) (v : G.toSerreGraph.V) :
    orientOutDeg G O hO c v =
      (chainEquivOrient G O hO c).sum fun d val ↦
        @ite ℤ (G.toSerreGraph.src d.1 = v) (Classical.propDecidable _) val 0 := by
  classical
  rw [orientOutDeg]

theorem orientInDeg_def (O : Set G.toSerreGraph.E) (hO : G.toSerreGraph.IsOrientation O)
    (c : Chain1 G) (v : G.toSerreGraph.V) :
    orientInDeg G O hO c v =
      (chainEquivOrient G O hO c).sum fun d val ↦
        @ite ℤ (G.toSerreGraph.tgt d.1 = v) (Classical.propDecidable _) val 0 := by
  classical
  rw [orientInDeg]

theorem vertexDeg_eq_orientOutDeg_sub_orientInDeg (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) (c : Chain1 G) (v : G.toSerreGraph.V) :
    vertexDeg G c v = orientOutDeg G O hO c v - orientInDeg G O hO c v := by
  classical
  let c' := chainEquivOrient G O hO c
  have hc : c = (chainEquivOrient G O hO).symm c' :=
    ((chainEquivOrient G O hO).symm_apply_apply c).symm
  suffices h : ∀ x : O →₀ ℤ,
      vertexDeg G ((chainEquivOrient G O hO).symm x) v =
        x.sum (fun d val ↦ if G.toSerreGraph.src d.1 = v then val else 0) -
          x.sum (fun d val ↦ if G.toSerreGraph.tgt d.1 = v then val else 0) by
    have h' := h c'
    rw [← hc] at h'
    simpa [orientOutDeg, orientInDeg, c'] using h'
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, vertexDeg_add, ha, hb]
    rw [Finsupp.sum_add_index' (by intro _; simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
    rw [Finsupp.sum_add_index' (by intro _; simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
    ring
  | single d r =>
    rw [chainEquivOrient_symm_apply, Finsupp.linearCombination_single, vertexDeg_smul]
    simp only [Finsupp.sum_single_index, ite_self]
    by_cases hloop : G.toSerreGraph.src d.1 = G.toSerreGraph.tgt d.1
    · rw [vertexDeg_dartChain_of_src_eq_tgt G hloop v, mul_zero, hloop]
      ring
    · by_cases hs : G.toSerreGraph.src d.1 = v
      · have ht : G.toSerreGraph.tgt d.1 ≠ v := fun h ↦ hloop (hs.trans h.symm)
        rw [← hs, vertexDeg_dartChain_src_of_ne G hloop, hs]
        simp [ht]
      · by_cases ht : G.toSerreGraph.tgt d.1 = v
        · rw [← ht, vertexDeg_dartChain_tgt_of_ne G hloop, ht]
          simp [hs]
        · rw [vertexDeg_dartChain_of_ne G hs ht]
          simp [hs, ht]

/-- First integral homology group `H_1(G, ℤ)` (`D:homology`). -/
noncomputable def H1 : Submodule ℤ (Chain1 G) :=
  G.toSerreGraph.cycleLattice (canonOrient G)

theorem H1_def : H1 G = G.toSerreGraph.cycleLattice (canonOrient G) := by
  rw [H1]

/-- Balancing condition characterizing `H_1(G, ℤ)`: `α ∈ H_1(G, ℤ)` iff `deg_α(v) = 0` for all
`v ∈ V(G)`. -/
@[simp] theorem mem_H1_iff (c : Chain1 G) :
    c ∈ H1 G ↔ ∀ v : G.toSerreGraph.V, vertexDeg G c v = 0 := by
  rw [H1, TauCeti.SerreGraph.mem_cycleLattice_iff, DFunLike.ext_iff]
  simp [vertexDeg]

/-- Abelianization `P^{ab} ∈ C_1(G, ℤ)` of a Serre path `P` (`D:homology`). -/
noncomputable def pathAb {a : G.toSerreGraph.V} :
    ∀ {b : G.toSerreGraph.V}, G.toSerreGraph.Path a b → Chain1 G
  | _, .nil => 0
  | _, .cons q e => pathAb q + dartChain G e.1

@[simp] theorem pathAb_nil (a : G.toSerreGraph.V) :
    pathAb G (Quiver.Path.nil : G.toSerreGraph.Path a a) = 0 := by
  rw [pathAb]

@[simp] theorem pathAb_cons {a b c : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b)
    (e : Quiver.Hom (V := G.toSerreGraph.V) b c) :
    pathAb G (p.cons e) = pathAb G p + dartChain G e.1 := by
  rw [pathAb]

@[simp] theorem pathAb_comp {a b c : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b)
    (q : G.toSerreGraph.Path b c) :
    pathAb G (p.comp q) = pathAb G p + pathAb G q := by
  induction q with
  | nil => simp
  | cons q e ih => simp [ih, add_assoc]

@[simp] theorem pathAb_cast {a b a' b' : G.toSerreGraph.V} (ha : a = a') (hb : b = b')
    (p : G.toSerreGraph.Path a b) :
    pathAb G (p.cast ha hb) = pathAb G p := by
  subst ha; subst hb; rfl

theorem pathAb_eq_sum_darts {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    pathAb G p = ((TauCeti.SerreGraph.Path.darts G.toSerreGraph p).map (dartChain G)).sum := by
  induction p with
  | nil => simp [TauCeti.SerreGraph.Path.darts_nil]
  | cons q e ih => simp [TauCeti.SerreGraph.Path.darts_cons, ih]

/-- Master vertex-degree identity for walk abelianizations (`L:balancing`). -/
theorem vertexDeg_pathAb {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b)
    (v : G.toSerreGraph.V) :
    vertexDeg G (pathAb G p) v =
      @ite ℤ (a = v) (Classical.propDecidable _) 1 0 -
        @ite ℤ (b = v) (Classical.propDecidable _) 1 0 := by
  classical
  induction p with
  | nil => simp
  | @cons b' c' p' e ih =>
    have hb : G.toSerreGraph.src e.1 = b' := e.2.1
    have hc : G.toSerreGraph.tgt e.1 = c' := e.2.2
    rw [pathAb_cons, vertexDeg_add, ih]
    by_cases hloop : G.toSerreGraph.src e.1 = G.toSerreGraph.tgt e.1
    · have hbc : b' = c' := hb.symm.trans (hloop.trans hc)
      rw [vertexDeg_dartChain_of_src_eq_tgt G hloop v, hbc]
      ring
    · by_cases hbv : b' = v
      · have hsv : G.toSerreGraph.src e.1 = v := hb.trans hbv
        have hcv : c' ≠ v := fun hk ↦ hloop (hsv.trans (hc.trans hk).symm)
        rw [← hsv, vertexDeg_dartChain_src_of_ne G hloop]
        split_ifs <;> simp_all
      · by_cases hcv : c' = v
        · have htv : G.toSerreGraph.tgt e.1 = v := hc.trans hcv
          rw [← htv, vertexDeg_dartChain_tgt_of_ne G hloop]
          split_ifs <;> simp_all
        · rw [vertexDeg_dartChain_of_ne G (by rw [hb]; exact hbv) (by rw [hc]; exact hcv)]
          split_ifs <;> simp_all

/-- Any closed walk has abelianization in `H_1(G, ℤ)` (`L:balancing`). -/
theorem pathAb_mem_H1_of_closed {a : G.toSerreGraph.V} (p : G.toSerreGraph.Path a a) :
    pathAb G p ∈ H1 G := by
  rw [mem_H1_iff]
  intro v
  rw [vertexDeg_pathAb, sub_self]

/-- For a non-closed walk `P` from `P(0)` to `P(1)`, `deg_{P^{ab}}(P(0)) = 1` (`L:balancing`). -/
theorem vertexDeg_pathAb_start {a b : G.toSerreGraph.V} (hab : a ≠ b)
    (p : G.toSerreGraph.Path a b) :
    vertexDeg G (pathAb G p) a = 1 := by
  classical
  rw [vertexDeg_pathAb]
  split_ifs <;> simp_all

/-- For a non-closed walk `P` from `P(0)` to `P(1)`, `deg_{P^{ab}}(P(1)) = -1` (`L:balancing`). -/
theorem vertexDeg_pathAb_end {a b : G.toSerreGraph.V} (hab : a ≠ b)
    (p : G.toSerreGraph.Path a b) :
    vertexDeg G (pathAb G p) b = -1 := by
  classical
  rw [vertexDeg_pathAb]
  split_ifs <;> simp_all

/-- Any vertex `v ∉ {P(0), P(1)}` satisfies the balancing condition for `P^{ab}` (`L:balancing`). -/
theorem vertexDeg_pathAb_of_ne {a b v : G.toSerreGraph.V} (hva : v ≠ a) (hvb : v ≠ b)
    (p : G.toSerreGraph.Path a b) :
    vertexDeg G (pathAb G p) v = 0 := by
  classical
  rw [vertexDeg_pathAb]
  split_ifs <;> simp_all

end Homology

end Papers.arxiv_2503_09087
