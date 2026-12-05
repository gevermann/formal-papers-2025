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

public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2503_09087.ShortestCircuit

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Orderings and Edge Doubling for 1c-TRP (`D:parital`, `Pr:1c-TRP`, `D:doubling`)

Formalizes the first half of Section 5 of `arXiv:2503.09087v1` (*Shortest Circuits in Homology
Classes of Graphs*, Ye Luo): partial orderings on partial orientations and `1`-chains
(`D:parital`), the 1c-TRP of type `(1, 1)` (`Pr:1c-TRP`, `Pr:1c-TRP-new`), and the edge-doubling
trick (`D:doubling`) relating valid closed walks on `G` to circuits in `Λ_{\hat{G}}(α) ∩ H_1`.

## Main declarations

- `partialOrientLe`, `chainLeRel`, `chainLe`, `chainUpperCone`, `l1Norm_mono_of_chainLe`:
  partial orderings on `PartialOrient G` and `Chain1 G` (`D:parital`, `L611--620`).
- `IsTaskMatrix`, `walkTransitionCount`, `IsValidTrpWalk`, `IsOptimalTrpWalk`:
  1c-TRP of type `(1, 1)` (`Pr:1c-TRP`, `Pr:1c-TRP-new`, `L604--625`).
- `doubledGraph`, `doubledMetric`, `doubledProjPath`, `doubledOrient`, `taskMatrixLift`,
  `liftClosedWalkToCircuit`, `circuitProj_isValidTrpWalk`, `doubledGraph_cone_inter_H1_nonempty`:
  edge-doubling trick and walk-circuit correspondence (`D:doubling`, `L629--637`).

## Source correspondence

- `DCC-arxiv.tex`, Section 5 (`L599--638`, `L671--673`).
-/

public section

namespace Papers.arxiv_2503_09087

open Set
open scoped BigOperators Graph

universe u v

/-! ### Partial Orderings (`D:parital`, `L611--620`) -/

section PartialOrderings

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Partial order `o₁ ≤ o₂` on partial orientations (`D:parital`(i), `L614`). -/
def partialOrientLe (o₁ o₂ : PartialOrient G) : Prop :=
  o₁.supp ≤ o₂.supp ∧ o₁.darts ⊆ o₂.darts

theorem partialOrientLe_def (o₁ o₂ : PartialOrient G) :
    partialOrientLe G o₁ o₂ ↔ o₁.supp ≤ o₂.supp ∧ o₁.darts ⊆ o₂.darts := Iff.rfl

/-- `o₁ ≤ o₂` iff `supp(o₁) ≤ supp(o₂)` and `o₂` agrees with `o₁` on `E(supp(o₁))` (`L614`). -/
theorem partialOrientLe_iff_restrict (o₁ o₂ : PartialOrient G) :
    partialOrientLe G o₁ o₂ ↔
      o₁.supp ≤ o₂.supp ∧
        ∀ d : G.toSerreGraph.E, d.1.1 ∈ E(o₁.supp) → (d ∈ o₂.darts ↔ d ∈ o₁.darts) := by
  refine ⟨fun ⟨hs, hsub⟩ ↦ ⟨hs, fun d hd ↦ ⟨fun hd₂ ↦ ?_, fun hd₁ ↦ hsub hd₁⟩⟩,
    fun ⟨hs, hr⟩ ↦ ⟨hs, fun d hd ↦ (hr d (o₁.darts_subset d hd)).mpr hd⟩⟩
  rw [o₁.darts_ori d hd]; intro hrev
  exact (o₂.darts_ori d (hs.edgeSet_mono hd)).mp hd₂ (hsub hrev)

instance instPartialOrderPartialOrient : PartialOrder (PartialOrient G) where
  le := partialOrientLe G
  le_refl o := (partialOrientLe_def G o o).mpr ⟨le_rfl, Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := by
    obtain ⟨hs₁, hd₁⟩ := (partialOrientLe_def G _ _).mp h₁
    obtain ⟨hs₂, hd₂⟩ := (partialOrientLe_def G _ _).mp h₂
    exact (partialOrientLe_def G _ _).mpr ⟨hs₁.trans hs₂, hd₁.trans hd₂⟩
  le_antisymm _ _ h₁ h₂ := by
    obtain ⟨hs₁, hd₁⟩ := (partialOrientLe_def G _ _).mp h₁
    obtain ⟨hs₂, hd₂⟩ := (partialOrientLe_def G _ _).mp h₂
    exact PartialOrient.ext (le_antisymm hs₁ hs₂) (Subset.antisymm hd₁ hd₂)

theorem partialOrient_le_iff (o₁ o₂ : PartialOrient G) :
    o₁ ≤ o₂ ↔ o₁.supp ≤ o₂.supp ∧ o₁.darts ⊆ o₂.darts := Iff.rfl

private theorem suppGraph_le_of_edgeSet_subset {H : Graph α β} (hHG : H ≤ G) {c : Chain1 G}
    (hE : suppEdges G c ⊆ E(H)) : suppGraph G c ≤ H where
  vertexSet_mono v hv := by
    rw [vertexSet_suppGraph, mem_ofPred_eq] at hv; obtain ⟨e, he, hi⟩ := hv
    exact ((hHG.inc_congr (hE he)).mpr hi).vertex_mem
  isLink_mono e x y h :=
    (hHG.isLink_iff (hE (edgeSet_suppGraph G c ▸ h.edge_mem))).mpr
      ((suppGraph_le G c).isLink_mono h)

/-- Relative partial order `α ≤_o β` on `C_1(G, ℤ)` with respect to `o` (`D:parital`(ii)). -/
def chainLeRel (o : PartialOrient G) (a b : Chain1 G) : Prop :=
  suppGraph G (b - a) ≤ o.supp ∧ ∀ d ∈ o.darts, 0 ≤ dartDeg G (b - a) d

theorem chainLeRel_def (o : PartialOrient G) (a b : Chain1 G) :
    chainLeRel G o a b ↔
      suppGraph G (b - a) ≤ o.supp ∧ ∀ d ∈ o.darts, 0 ≤ dartDeg G (b - a) d := Iff.rfl

/-- `α ≤_o β` iff every dart with strictly positive `(β - α)`-degree lies in `o.darts`. -/
theorem chainLeRel_iff_pos_dartDeg_mem (o : PartialOrient G) (a b : Chain1 G) :
    chainLeRel G o a b ↔ ∀ d : G.toSerreGraph.E, 0 < dartDeg G (b - a) d → d ∈ o.darts := by
  refine ⟨fun ⟨hsupp, hnn⟩ d hpos ↦ ?_, fun hpos ↦ ⟨?_, ?_⟩⟩
  · have he : d.1.1 ∈ E(o.supp) := hsupp.edgeSet_mono
      (by rw [edgeSet_suppGraph, mem_suppEdges_iff]; exact ⟨d, rfl, hpos⟩)
    rw [o.darts_ori d he]; intro hrev; have h0 := hnn _ hrev; rw [dartDeg_rev] at h0; omega
  · refine suppGraph_le_of_edgeSet_subset G o.supp_le fun e he ↦ ?_
    obtain ⟨d, rfl, hd⟩ := (mem_suppEdges_iff G (b - a) e).mp he
    exact o.darts_subset d (hpos d hd)
  · intro d hd; by_contra hlt
    exact (o.darts_ori d (o.darts_subset d hd)).mp hd
      (hpos (G.toSerreGraph.rev d) (by rw [dartDeg_rev]; omega))

/-- `chainLeRel G o` is a partial order on `Chain1 G` (`D:parital`(ii)). -/
theorem isPartialOrder_chainLeRel (o : PartialOrient G) :
    IsPartialOrder (Chain1 G) (chainLeRel G o) where
  refl a := (chainLeRel_iff_pos_dartDeg_mem G o a a).mpr fun _ h ↦ by simp at h
  trans a b c hab hbc := (chainLeRel_iff_pos_dartDeg_mem G o a c).mpr fun d hd ↦ by
    have h1 := (chainLeRel_iff_pos_dartDeg_mem G o a b).mp hab d
    have h2 := (chainLeRel_iff_pos_dartDeg_mem G o b c).mp hbc d
    simp only [dartDeg_sub] at hd h1 h2
    by_cases h : dartDeg G a d < dartDeg G b d <;> [exact h1 (by omega); exact h2 (by omega)]
  antisymm a b hab hba := ext_dartDeg G fun d ↦ by
    have h1 := (chainLeRel_iff_pos_dartDeg_mem G o a b).mp hab
    have h2 := (chainLeRel_iff_pos_dartDeg_mem G o b a).mp hba
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := h1 d (by rw [dartDeg_sub]; omega)
      exact (o.darts_ori d (o.darts_subset d hm)).mp hm
        (h2 (G.toSerreGraph.rev d) (by rw [dartDeg_rev, dartDeg_sub]; omega))
    · have hm := h2 d (by rw [dartDeg_sub]; omega)
      exact (o.darts_ori d (o.darts_subset d hm)).mp hm
        (h1 (G.toSerreGraph.rev d) (by rw [dartDeg_rev, dartDeg_sub]; omega))

private theorem dartDeg_finsupp_sum_nat (f : G.toSerreGraph.E →₀ ℕ) (d₀ : G.toSerreGraph.E) :
    dartDeg G (f.sum fun d c ↦ (c : ℤ) • dartChain G d) d₀ =
      (f d₀ : ℤ) - (f (G.toSerreGraph.rev d₀) : ℤ) := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add d c g _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; exact add_smul _ _ _),
      Finsupp.sum_single_index (by simp), dartDeg_add, ih, Finsupp.add_apply, Finsupp.add_apply,
      dartDeg_smul]
    by_cases h1 : d₀ = d
    · subst h1; rw [dartDeg_dartChain_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (G.toSerreGraph.rev_ne d₀)]; push_cast; ring
    · by_cases h2 : d₀ = G.toSerreGraph.rev d
      · subst h2; rw [dartDeg_rev, dartDeg_dartChain_self, Finsupp.single_eq_of_ne h1,
          TauCeti.SerreGraph.rev_rev, Finsupp.single_eq_same]; push_cast; ring
      · have h3 : G.toSerreGraph.rev d₀ ≠ d := fun h ↦
          h2 (by simpa [TauCeti.SerreGraph.rev_rev] using congrArg G.toSerreGraph.rev h)
        rw [dartDeg_dartChain_of_ne G h1 h2, Finsupp.single_eq_of_ne h1,
          Finsupp.single_eq_of_ne h3]; push_cast; ring

/-- Sum characterization of `α ≤_o β` (`D:parital`(ii), `L615`): `β - α` is a nonnegative integral
combination of darts in `o.darts`. -/
theorem chainLeRel_iff_exists_sum (o : PartialOrient G) (a b : Chain1 G) :
    chainLeRel G o a b ↔
      ∃ f : G.toSerreGraph.E →₀ ℕ,
        (∀ d ∈ f.support, d ∈ o.darts) ∧ b - a = f.sum fun d c ↦ (c : ℤ) • dartChain G d := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨f, hf, heq⟩ ↦ (chainLeRel_iff_pos_dartDeg_mem G o a b).mpr fun d hp ↦
    by rw [heq, dartDeg_finsupp_sum_nat] at hp; exact hf d (Finsupp.mem_support_iff.mpr (by omega))⟩
  have hpos := (chainLeRel_iff_pos_dartDeg_mem G o a b).mp hle
  let s : Finset G.toSerreGraph.E :=
    (b - a).support.image fun e ↦ if e.1 ∈ o.darts then e.1 else G.toSerreGraph.rev e.1
  let g : G.toSerreGraph.E → ℕ := fun d ↦ if d ∈ o.darts then (dartDeg G (b - a) d).toNat else 0
  have hsupp : ∀ d, g d ≠ 0 → d ∈ s := fun d hgd ↦ by
    have hm : d ∈ o.darts := by by_contra hn; exact hgd (by simp [g, hn])
    have hp : 0 < dartDeg G (b - a) d := by
      have : (dartDeg G (b - a) d).toNat ≠ 0 := by simpa [g, hm] using hgd
      omega
    rw [Finset.mem_image]; obtain ⟨e, b₀⟩ := d; let x : canonOrient G := ⟨(e, true), rfl⟩
    refine ⟨x, Finsupp.mem_support_iff.mpr ?_, ?_⟩
    · cases b₀
      · rw [show (e, false) = G.toSerreGraph.rev x.1 by simp [x], dartDeg_rev, dartDeg_pos] at hp
        omega
      · change 0 < dartDeg G (b - a) x.1 at hp; rw [dartDeg_pos] at hp; omega
    · cases b₀
      · have hx : x.1 ∉ o.darts := fun h ↦
          (o.darts_ori x.1 (o.darts_subset x.1 h)).mp h (by simpa [x] using hm)
        simp [hx, x]
      · simp [show x.1 ∈ o.darts from hm, x]
  let f : G.toSerreGraph.E →₀ ℕ := Finsupp.onFinset s g hsupp
  refine ⟨f, fun d hd ↦ by
      have hne : g d ≠ 0 := by simpa [f] using Finsupp.mem_support_iff.mp hd
      by_contra hn; exact hne (by simp [g, hn]), ext_dartDeg G fun d ↦ ?_⟩
  rw [dartDeg_finsupp_sum_nat]
  by_cases hd : d ∈ o.darts
  · have hr := (o.darts_ori d (o.darts_subset d hd)).mp hd; have hnn := hle.2 d hd
    simp only [f, Finsupp.onFinset_apply, g, hd, hr, ↓reduceIte, Nat.cast_zero, sub_zero]; omega
  · by_cases hr : G.toSerreGraph.rev d ∈ o.darts
    · have hnn := hle.2 _ hr
      simp only [f, Finsupp.onFinset_apply, g, hd, hr, ↓reduceIte, Nat.cast_zero, zero_sub]
      rw [dartDeg_rev] at hnn ⊢; omega
    · simp only [f, Finsupp.onFinset_apply, g, hd, hr, ↓reduceIte, Nat.cast_zero, sub_self]
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hr (hpos (G.toSerreGraph.rev d) (by rw [dartDeg_rev]; omega))
      · exact hd (hpos d hgt)

/-- Partial order `α ≤ β` on `C_1(G, ℤ)` (`D:parital`(iii), `L616`). -/
def chainLe (a b : Chain1 G) : Prop :=
  alphaOrient G a ≤ alphaOrient G b ∧ chainLeRel G (alphaOrient G b) a b

theorem chainLe_def (a b : Chain1 G) :
    chainLe G a b ↔ alphaOrient G a ≤ alphaOrient G b ∧ chainLeRel G (alphaOrient G b) a b :=
  Iff.rfl

/-- Coordinatewise characterization of `α ≤ β`: `0 < deg_α(d) → deg_α(d) ≤ deg_β(d)`. -/
theorem chainLe_iff_dartDeg (a b : Chain1 G) :
    chainLe G a b ↔ ∀ d : G.toSerreGraph.E, 0 < dartDeg G a d → dartDeg G a d ≤ dartDeg G b d := by
  refine ⟨fun ⟨ho, hrel⟩ d hp ↦ ?_, fun h ↦ ?_⟩
  · have hnn := hrel.2 d (((partialOrient_le_iff G _ _).mp ho).2
      ((mem_alphaOrient_darts_iff G a d).mpr hp))
    rw [dartDeg_sub] at hnn; omega
  · refine ⟨(partialOrient_le_iff G _ _).mpr ?_,
      (chainLeRel_iff_pos_dartDeg_mem G _ a b).mpr fun d hp ↦ ?_⟩
    · rw [supp_alphaOrient, supp_alphaOrient]
      refine ⟨suppGraph_le_of_edgeSet_subset G (suppGraph_le G b) fun e he ↦ ?_, fun d hd ↦ ?_⟩
      · obtain ⟨d, rfl, hd⟩ := (mem_suppEdges_iff G a e).mp he
        exact (edgeSet_suppGraph G b).symm ▸ (mem_suppEdges_iff G b _).mpr
          ⟨d, rfl, lt_of_lt_of_le hd (h d hd)⟩
      · rw [mem_alphaOrient_darts_iff] at hd ⊢; exact lt_of_lt_of_le hd (h d hd)
    · rw [mem_alphaOrient_darts_iff]; rw [dartDeg_sub] at hp; by_contra hle
      have hbr := h (G.toSerreGraph.rev d) (by rw [dartDeg_rev]; omega)
      rw [dartDeg_rev, dartDeg_rev] at hbr; omega

/-- `chainLe G` is a partial order on `Chain1 G` (`D:parital`(iii)). -/
theorem isPartialOrder_chainLe : IsPartialOrder (Chain1 G) (chainLe G) where
  refl a := (chainLe_iff_dartDeg G a a).mpr fun _ _ ↦ le_rfl
  trans a b c hab hbc := (chainLe_iff_dartDeg G a c).mpr fun d hp ↦
    let h1 := (chainLe_iff_dartDeg G a b).mp hab d hp
    h1.trans ((chainLe_iff_dartDeg G b c).mp hbc d (lt_of_lt_of_le hp h1))
  antisymm a b hab hba := ext_dartDeg G fun d ↦ by
    have h1 := (chainLe_iff_dartDeg G a b).mp hab
    have h2 := (chainLe_iff_dartDeg G b a).mp hba
    rcases lt_trichotomy (dartDeg G a d) 0 with hlt | heq | hgt
    · have ha : 0 < dartDeg G a (G.toSerreGraph.rev d) := by rw [dartDeg_rev]; omega
      have h3 := h1 (G.toSerreGraph.rev d) ha
      have h4 := h2 (G.toSerreGraph.rev d) (lt_of_lt_of_le ha h3)
      rw [dartDeg_rev, dartDeg_rev] at h3 h4; omega
    · rcases lt_trichotomy (dartDeg G b d) 0 with hlt' | heq' | hgt'
      · have h4 := h2 (G.toSerreGraph.rev d) (by rw [dartDeg_rev]; omega)
        rw [dartDeg_rev, dartDeg_rev] at h4; omega
      · exact heq.trans heq'.symm
      · have h4 := h2 d hgt'; omega
    · have h3 := h1 d hgt; have h4 := h2 d (lt_of_lt_of_le hgt h3); omega

/-- Monotonicity of `‖·‖_μ` under `chainLe`: `α ≤ β` implies `‖α‖_μ ≤ ‖β‖_μ` when `μ ≥ 0`. -/
theorem l1Norm_mono_of_chainLe {μ : β → ℝ} (hμ : ∀ e ∈ E(G), 0 ≤ μ e) {a b : Chain1 G}
    (hle : chainLe G a b) : l1Norm G μ a ≤ l1Norm G μ b := by
  have habs : ∀ e : canonOrient G, |(a e : ℝ)| ≤ |(b e : ℝ)| := fun e ↦ by
    rcases lt_trichotomy (a e) 0 with hlt | heq | hgt
    · have hr := (chainLe_iff_dartDeg G a b).mp hle (G.toSerreGraph.rev e.1)
        (by rw [dartDeg_rev, dartDeg_pos]; omega)
      rw [dartDeg_rev, dartDeg_pos, dartDeg_rev, dartDeg_pos] at hr
      have h1 : (a e : ℝ) < 0 := by exact_mod_cast hlt
      have h2 : (b e : ℝ) ≤ (a e : ℝ) := by exact_mod_cast (by omega : b e ≤ a e)
      rw [abs_of_neg h1, abs_of_neg (lt_of_le_of_lt h2 h1)]; linarith
    · rw [heq, Int.cast_zero, abs_zero]; exact abs_nonneg _
    · have hp := (chainLe_iff_dartDeg G a b).mp hle e.1 (by rwa [dartDeg_pos])
      rw [dartDeg_pos, dartDeg_pos] at hp
      have h1 : (0 : ℝ) < a e := by exact_mod_cast hgt
      have h2 : (a e : ℝ) ≤ b e := by exact_mod_cast hp
      rw [abs_of_pos h1, abs_of_pos (lt_of_lt_of_le h1 h2)]; exact h2
  have hsupp : a.support ⊆ b.support := fun e he ↦ by
    rw [Finsupp.mem_support_iff] at he ⊢; intro hb0
    have h0 := habs e; rw [hb0, Int.cast_zero, abs_zero] at h0
    exact he (by exact_mod_cast abs_nonpos_iff.mp h0)
  rw [l1Norm_def, l1Norm_def, Finsupp.sum, Finsupp.sum]
  exact (Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_right (habs e) (hμ e.1.1.1 e.1.1.2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsupp fun e _ _ ↦
        mul_nonneg (abs_nonneg _) (hμ e.1.1.1 e.1.1.2))

/-- Monotonicity of the unweighted `L^1` norm under `chainLe`. -/
theorem edgeNorm_mono_of_chainLe {a b : Chain1 G} (hle : chainLe G a b) :
    edgeNorm G a ≤ edgeNorm G b := by
  have h := l1Norm_mono_of_chainLe G (μ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hle
  rw [l1Norm_one_eq_edgeNorm, l1Norm_one_eq_edgeNorm] at h; exact_mod_cast h

/-- Upper cone `Λ_G(α) := {β ∈ C_1(G, ℤ) | α ≤ β}` (`L620`). -/
def chainUpperCone (a : Chain1 G) : Set (Chain1 G) := {b | chainLe G a b}

@[simp] theorem mem_chainUpperCone_iff (a b : Chain1 G) :
    b ∈ chainUpperCone G a ↔ chainLe G a b := Iff.rfl

end PartialOrderings

/-! ### 1c-TRP of Type `(1, 1)` (`Pr:1c-TRP`, `Pr:1c-TRP-new`, `L604--625`) -/

section TrpDefinitions

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Task matrix `Q : α → α → ℕ` on `G`: `q_{uv} = 0` whenever `u, v` are not adjacent (`L624`). -/
def IsTaskMatrix (Q : α → α → ℕ) : Prop := ∀ u v, 0 < Q u v → G.Adj u v

theorem isTaskMatrix_def (Q : α → α → ℕ) :
    IsTaskMatrix G Q ↔ ∀ u v, 0 < Q u v → G.Adj u v := Iff.rfl

/-- Transition count `θ_{u,w}(P)`: times `P` traverses a dart from `u` to `w` (`L624`). -/
noncomputable def walkTransitionCount {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (u w : G.toSerreGraph.V) : ℕ := by
  classical
  exact (TauCeti.SerreGraph.Path.darts G.toSerreGraph p).countP
    fun d ↦ decide (G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d = w)

theorem walkTransitionCount_eq_countP [DecidableEq G.toSerreGraph.V] {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (u w : G.toSerreGraph.V) :
    walkTransitionCount G p u w =
      (TauCeti.SerreGraph.Path.darts G.toSerreGraph p).countP
        fun d ↦ decide (G.toSerreGraph.src d = u ∧ G.toSerreGraph.tgt d = w) := by
  classical
  rw [walkTransitionCount]; congr 1; ext d; simp

@[simp] theorem walkTransitionCount_nil (a u w : G.toSerreGraph.V) :
    walkTransitionCount G (Quiver.Path.nil : G.toSerreGraph.Path a a) u w = 0 := by
  classical
  rw [walkTransitionCount_eq_countP, TauCeti.SerreGraph.Path.darts_nil, List.countP_nil]

@[simp] theorem walkTransitionCount_cons {a b c : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (f : Quiver.Hom (V := G.toSerreGraph.V) b c)
    (u w : G.toSerreGraph.V) :
    walkTransitionCount G (p.cons f) u w =
      walkTransitionCount G p u w + @ite ℕ (b = u ∧ c = w) (Classical.propDecidable _) 1 0 := by
  classical
  rw [walkTransitionCount_eq_countP, walkTransitionCount_eq_countP,
    TauCeti.SerreGraph.Path.darts_cons, List.countP_append, List.countP_singleton, f.2.1, f.2.2]
  by_cases h : b = u ∧ c = w <;> simp [h]

@[simp] theorem walkTransitionCount_comp {a b c : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (q : G.toSerreGraph.Path b c) (u w : G.toSerreGraph.V) :
    walkTransitionCount G (p.comp q) u w =
      walkTransitionCount G p u w + walkTransitionCount G q u w := by
  classical
  rw [walkTransitionCount_eq_countP, walkTransitionCount_eq_countP, walkTransitionCount_eq_countP,
    TauCeti.SerreGraph.Path.darts_comp, List.countP_append]

@[simp] theorem walkTransitionCount_cast {a b a' b' : G.toSerreGraph.V} (ha : a = a')
    (hb : b = b') (p : G.toSerreGraph.Path a b) (u w : G.toSerreGraph.V) :
    walkTransitionCount G (p.cast ha hb) u w = walkTransitionCount G p u w := by
  subst ha hb; rfl

/-- Valid closed walk for 1c-TRP of type `(1, 1)` (`Pr:1c-TRP-new`, `L624`). -/
def IsValidTrpWalk (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V)
    (p : G.toSerreGraph.Path v₀ v₀) : Prop :=
  ∀ u w : G.toSerreGraph.V, Q u.1 w.1 ≤ walkTransitionCount G p u w

theorem isValidTrpWalk_def (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V)
    (p : G.toSerreGraph.Path v₀ v₀) :
    IsValidTrpWalk G Q v₀ p ↔
      ∀ u w : G.toSerreGraph.V, Q u.1 w.1 ≤ walkTransitionCount G p u w := Iff.rfl

/-- Optimal solution to 1c-TRP of type `(1, 1)` (`Pr:1c-TRP-new`, `L624`). -/
def IsOptimalTrpWalk (μ : β → ℝ) (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V)
    (p : G.toSerreGraph.Path v₀ v₀) : Prop :=
  IsValidTrpWalk G Q v₀ p ∧
    ∀ p' : G.toSerreGraph.Path v₀ v₀,
      IsValidTrpWalk G Q v₀ p' → pathLength G μ p ≤ pathLength G μ p'

theorem isOptimalTrpWalk_def (μ : β → ℝ) (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V)
    (p : G.toSerreGraph.Path v₀ v₀) :
    IsOptimalTrpWalk G μ Q v₀ p ↔
      IsValidTrpWalk G Q v₀ p ∧
        ∀ p' : G.toSerreGraph.Path v₀ v₀,
          IsValidTrpWalk G Q v₀ p' → pathLength G μ p ≤ pathLength G μ p' := Iff.rfl

end TrpDefinitions

/-! ### Edge Doubling Trick (`D:doubling`, `L629--637`) -/

section EdgeDoubling

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Edge doubling `\hat{G}` of `G` (`D:doubling`(i), `L632--633`): vertex set `V(G)` and two
parallel copies `(e, false)` and `(e, true)` of every edge `e ∈ E(G)`. -/
@[expose] def doubledGraph : Graph α (β × Bool) where
  vertexSet := V(G)
  edgeSet := E(G) ×ˢ Set.univ
  IsLink e x y := G.IsLink e.1 x y
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := G.eq_or_eq_of_isLink_of_isLink h1 h2
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_prod, Set.mem_univ, and_true]; exact G.edge_mem_iff_exists_isLink e.1
  left_mem_of_isLink _ _ _ h := h.left_mem

@[simp] theorem vertexSet_doubledGraph : V(doubledGraph G) = V(G) := rfl
@[simp] theorem edgeSet_doubledGraph : E(doubledGraph G) = E(G) ×ˢ Set.univ := rfl
@[simp] theorem doubledGraph_isLink (e : β × Bool) (x y : α) :
    (doubledGraph G).IsLink e x y ↔ G.IsLink e.1 x y := Iff.rfl
theorem doubledGraph_inc (e : β × Bool) (x : α) : (doubledGraph G).Inc e x ↔ G.Inc e.1 x := Iff.rfl

/-- Canonical vertex identification `V(G) → V(\hat{G})` at Serre-graph level. -/
@[expose] def doubledVert (v : G.toSerreGraph.V) : (doubledGraph G).toSerreGraph.V := ⟨v.1, v.2⟩

/-- Inverse vertex identification `V(\hat{G}) → V(G)` at Serre-graph level. -/
@[expose] def doubledVertInv (v : (doubledGraph G).toSerreGraph.V) : G.toSerreGraph.V := ⟨v.1, v.2⟩

@[simp] theorem doubledVert_val (v : G.toSerreGraph.V) : (doubledVert G v).1 = v.1 := rfl
@[simp] theorem doubledVertInv_val (v : (doubledGraph G).toSerreGraph.V) :
    (doubledVertInv G v).1 = v.1 := rfl
@[simp] theorem doubledVertInv_doubledVert (v : G.toSerreGraph.V) :
    doubledVertInv G (doubledVert G v) = v := rfl
@[simp] theorem doubledVert_doubledVertInv (v : (doubledGraph G).toSerreGraph.V) :
    doubledVert G (doubledVertInv G v) = v := rfl

theorem doubledGraph_connected (hG : G.Connected) : (doubledGraph G).Connected := by
  rw [Graph.connected_iff_forall_reachable] at hG ⊢
  refine ⟨hG.1, fun x y hx hy ↦ ?_⟩
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hG.2 hx hy); clear hy
  induction p with
  | nil => exact Graph.Reachable.refl hx
  | @cons a b _ e he _ ih =>
    exact ((doubledGraph_isLink G (e, false) a b).mpr he).reachable.trans (ih he.right_mem)

theorem doubledGraph_noIsolated (hG : NoIsolatedVertices G) :
    NoIsolatedVertices (doubledGraph G) := by
  rw [noIsolatedVertices_def] at hG ⊢; intro v hv; obtain ⟨e, he⟩ := hG v hv
  exact ⟨(e, false), ((doubledGraph G).mem_incidenceSet v (e, false)).mpr
    ((doubledGraph_inc G (e, false) v).mpr ((G.mem_incidenceSet v e).mp he))⟩

theorem doubledGraph_finite_vertexSet [Finite V(G)] : Finite V(doubledGraph G) :=
  inferInstanceAs (Finite V(G))

theorem doubledGraph_finite_edgeSet [Finite E(G)] : Finite E(doubledGraph G) :=
  ((Set.toFinite E(G)).prod (Set.toFinite (Set.univ : Set Bool))).to_subtype

/-- Induced edge metric `\hat{μ}(e, b) = μ(e)` on `\hat{G}` (`D:doubling`(i), `L633`). -/
@[expose] def doubledMetric (μ : β → ℝ) : β × Bool → ℝ := fun e ↦ μ e.1

@[simp] theorem doubledMetric_apply (μ : β → ℝ) (e : β × Bool) : doubledMetric μ e = μ e.1 := rfl

theorem isMetric_doubledMetric {μ : β → ℝ} (hμ : IsMetric G μ) :
    IsMetric (doubledGraph G) (doubledMetric μ) :=
  (isMetric_def _ _).mpr fun e he ↦ (isMetric_def G μ).mp hμ e.1 he.1

/-- Projection of a Serre arrow on `\hat{G}` to `G` (`D:doubling`(ii), `L634`). -/
noncomputable def doubledProjArrow {a b : (doubledGraph G).toSerreGraph.V}
    (f : Quiver.Hom (V := (doubledGraph G).toSerreGraph.V) a b) :
    Quiver.Hom (V := G.toSerreGraph.V) (doubledVertInv G a) (doubledVertInv G b) :=
  have hlink : G.IsLink f.1.1.1.1 a.1 b.1 :=
    ((doubledGraph G).toSerreGraph_isLink f.1 a b).mpr (.inl f.2)
  G.toSerreGraphArrow ⟨f.1.1.1.1, hlink.edge_mem⟩ (doubledVertInv G a) (doubledVertInv G b) hlink

@[simp] theorem doubledProjArrow_edge {a b : (doubledGraph G).toSerreGraph.V}
    (f : Quiver.Hom (V := (doubledGraph G).toSerreGraph.V) a b) :
    (doubledProjArrow G f).1.1.1 = f.1.1.1.1 := by
  rw [doubledProjArrow]; exact congrArg Subtype.val (G.toSerreGraphArrow_edge _ _ _ _)

/-- Projection map `π` from walks on `\hat{G}` to walks on `G` (`D:doubling`(ii), `L634`). -/
noncomputable def doubledProjPath {a : (doubledGraph G).toSerreGraph.V} :
    ∀ {b : (doubledGraph G).toSerreGraph.V},
      (doubledGraph G).toSerreGraph.Path a b →
        G.toSerreGraph.Path (doubledVertInv G a) (doubledVertInv G b)
  | _, .nil => .nil
  | _, .cons q f => (doubledProjPath q).cons (doubledProjArrow G f)

@[simp] theorem doubledProjPath_nil (a : (doubledGraph G).toSerreGraph.V) :
    doubledProjPath G (Quiver.Path.nil : (doubledGraph G).toSerreGraph.Path a a) = .nil := by
  rw [doubledProjPath]

@[simp] theorem doubledProjPath_cons {a b c : (doubledGraph G).toSerreGraph.V}
    (p : (doubledGraph G).toSerreGraph.Path a b)
    (f : Quiver.Hom (V := (doubledGraph G).toSerreGraph.V) b c) :
    doubledProjPath G (p.cons f) = (doubledProjPath G p).cons (doubledProjArrow G f) := by
  rw [doubledProjPath]

@[simp] theorem doubledProjPath_length {a b : (doubledGraph G).toSerreGraph.V}
    (p : (doubledGraph G).toSerreGraph.Path a b) : (doubledProjPath G p).length = p.length := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

/-- `π` preserves `μ`-length: `τ_μ(π(p)) = τ_{\hat{μ}}(p)` (`D:doubling`(ii)). -/
@[simp] theorem pathLength_doubledProjPath (μ : β → ℝ) {a b : (doubledGraph G).toSerreGraph.V}
    (p : (doubledGraph G).toSerreGraph.Path a b) :
    pathLength G μ (doubledProjPath G p) = pathLength (doubledGraph G) (doubledMetric μ) p := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

/-- `π` preserves vertex-to-vertex transition counts `θ_{u,w}`. -/
@[simp] theorem walkTransitionCount_doubledProjPath {a b : (doubledGraph G).toSerreGraph.V}
    (p : (doubledGraph G).toSerreGraph.Path a b) (u w : G.toSerreGraph.V) :
    walkTransitionCount G (doubledProjPath G p) u w =
      walkTransitionCount (doubledGraph G) p (doubledVert G u) (doubledVert G w) := by
  induction p with
  | nil => simp
  | @cons b' c' q f ih =>
    rw [doubledProjPath_cons, walkTransitionCount_cons, walkTransitionCount_cons, ih]; congr 1

/-- Canonical orientation `\hat{\mfrako}` on `\hat{G}` (`D:doubling`(iii), `L635`): `(e, false)`
takes the positive direction of `e` in `G.toSerreGraph`, and `(e, true)` takes the opposite. -/
def doubledOrient : Set (doubledGraph G).toSerreGraph.E :=
  {d | (d.1.1.2 = false ∧
      (doubledGraph G).toSerreGraph.src d =
        doubledVert G (G.toSerreGraph.src (⟨d.1.1.1, d.1.2.1⟩, true))) ∨
    (d.1.1.2 = true ∧
      (doubledGraph G).toSerreGraph.src d =
        doubledVert G (G.toSerreGraph.tgt (⟨d.1.1.1, d.1.2.1⟩, true)))}

theorem mem_doubledOrient_iff (d : (doubledGraph G).toSerreGraph.E) :
    d ∈ doubledOrient G ↔
      (d.1.1.2 = false ∧
        (doubledGraph G).toSerreGraph.src d =
          doubledVert G (G.toSerreGraph.src (⟨d.1.1.1, d.1.2.1⟩, true))) ∨
      (d.1.1.2 = true ∧
        (doubledGraph G).toSerreGraph.src d =
          doubledVert G (G.toSerreGraph.tgt (⟨d.1.1.1, d.1.2.1⟩, true))) := Iff.rfl

private theorem serre_src_ne_tgt_of_loopless [G.Loopless] (d : G.toSerreGraph.E) :
    G.toSerreGraph.src d ≠ G.toSerreGraph.tgt d := fun heq ↦ by
  have hl := (G.toSerreGraph_isLink d (G.toSerreGraph.src d) (G.toSerreGraph.tgt d)).mpr
    (.inl ⟨rfl, rfl⟩)
  rw [← heq] at hl; exact G.not_isLoopAt d.1.1 _ hl

private theorem doubled_dart_endpoints [G.Loopless] (d : (doubledGraph G).toSerreGraph.E) :
    let eG : G.edgeSet := ⟨d.1.1.1, d.1.2.1⟩
    ((doubledGraph G).toSerreGraph.src d = doubledVert G (G.toSerreGraph.src (eG, true)) ∧
      (doubledGraph G).toSerreGraph.tgt d = doubledVert G (G.toSerreGraph.tgt (eG, true))) ∨
    ((doubledGraph G).toSerreGraph.src d = doubledVert G (G.toSerreGraph.tgt (eG, true)) ∧
      (doubledGraph G).toSerreGraph.tgt d = doubledVert G (G.toSerreGraph.src (eG, true))) := by
  intro eG
  have h1 : G.IsLink eG.1 ((doubledGraph G).toSerreGraph.src d).1
      ((doubledGraph G).toSerreGraph.tgt d).1 :=
    ((doubledGraph G).toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩)
  have h2 : G.IsLink eG.1 (G.toSerreGraph.src (eG, true)).1 (G.toSerreGraph.tgt (eG, true)).1 :=
    (G.toSerreGraph_isLink (eG, true) _ _).mpr (.inl ⟨rfl, rfl⟩)
  have hne : (doubledGraph G).toSerreGraph.src d ≠ (doubledGraph G).toSerreGraph.tgt d := fun h ↦ by
    rw [← h] at h1; exact G.not_isLoopAt eG.1 _ h1
  rcases G.eq_or_eq_of_isLink_of_isLink h1 h2 with hs | hs
  · exact Or.inl ⟨Subtype.ext hs, Subtype.ext ((G.eq_or_eq_of_isLink_of_isLink h1.symm h2.symm).elim
      id fun ht ↦ absurd (Subtype.ext (hs.trans ht.symm)) hne)⟩
  · exact Or.inr ⟨Subtype.ext hs, Subtype.ext ((G.eq_or_eq_of_isLink_of_isLink h1.symm h2).elim
      id fun ht ↦ absurd (Subtype.ext (hs.trans ht.symm)) hne)⟩

/-- `\hat{\mfrako}` is a valid Serre orientation of `\hat{G}` whenever `G` is loopless. -/
theorem doubledOrient_isOrientation [G.Loopless] :
    (doubledGraph G).toSerreGraph.IsOrientation (doubledOrient G) := by
  rw [TauCeti.SerreGraph.isOrientation_iff]; intro d
  have hne : doubledVert G (G.toSerreGraph.src (⟨d.1.1.1, d.1.2.1⟩, true)) ≠
      doubledVert G (G.toSerreGraph.tgt (⟨d.1.1.1, d.1.2.1⟩, true)) := fun h ↦
    serre_src_ne_tgt_of_loopless G (⟨d.1.1.1, d.1.2.1⟩, true) (Subtype.ext (congrArg Subtype.val h))
  have hend := doubled_dart_endpoints G d
  rw [mem_doubledOrient_iff, mem_doubledOrient_iff, TauCeti.SerreGraph.src_rev]
  have hrev1 : ((doubledGraph G).toSerreGraph.rev d).1 = d.1 := rfl
  rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> cases hb : d.1.1.2 <;>
    simp only [hrev1, hs, ht, hne, hne.symm, Bool.false_eq_true, Bool.true_eq_false,
      true_and, false_and, or_false, false_or, not_false_eq_true, not_true_eq_false, iff_self]

/-- Oppositely oriented edge pairs in `\hat{\mfrako}` (`D:doubling`(iii), `L635`). -/
theorem doubledOrient_opposite [G.Loopless] {d₁ d₂ : (doubledGraph G).toSerreGraph.E}
    (h₁ : d₁ ∈ doubledOrient G) (h₂ : d₂ ∈ doubledOrient G)
    (he : d₁.1.1.1 = d₂.1.1.1) (hb₁ : d₁.1.1.2 = false) (hb₂ : d₂.1.1.2 = true) :
    (doubledGraph G).toSerreGraph.src d₁ = (doubledGraph G).toSerreGraph.tgt d₂ ∧
      (doubledGraph G).toSerreGraph.tgt d₁ = (doubledGraph G).toSerreGraph.src d₂ := by
  have heG : (⟨d₁.1.1.1, d₁.1.2.1⟩ : G.edgeSet) = ⟨d₂.1.1.1, d₂.1.2.1⟩ := Subtype.ext he
  have hne : doubledVert G (G.toSerreGraph.src (⟨d₁.1.1.1, d₁.1.2.1⟩, true)) ≠
      doubledVert G (G.toSerreGraph.tgt (⟨d₁.1.1.1, d₁.1.2.1⟩, true)) := fun h ↦
    serre_src_ne_tgt_of_loopless G (⟨d₁.1.1.1, d₁.1.2.1⟩, true)
      (Subtype.ext (congrArg Subtype.val h))
  have h1' : (doubledGraph G).toSerreGraph.src d₁ =
      doubledVert G (G.toSerreGraph.src (⟨d₁.1.1.1, d₁.1.2.1⟩, true)) := by
    rcases (mem_doubledOrient_iff G d₁).mp h₁ with ⟨_, h⟩ | ⟨hf, _⟩
    · exact h
    · rw [hb₁] at hf; cases hf
  have h2' : (doubledGraph G).toSerreGraph.src d₂ =
      doubledVert G (G.toSerreGraph.tgt (⟨d₁.1.1.1, d₁.1.2.1⟩, true)) := by
    rcases (mem_doubledOrient_iff G d₂).mp h₂ with ⟨hf, _⟩ | ⟨_, h⟩
    · rw [hb₂] at hf; cases hf
    · exact h.trans (by rw [heG])
  have he1 := doubled_dart_endpoints G d₁; have he2 := doubled_dart_endpoints G d₂
  rw [← heG] at he2
  rcases he1 with ⟨hs1, ht1⟩ | ⟨hs1, _⟩
  · rcases he2 with ⟨hs2, _⟩ | ⟨hs2, ht2⟩
    · exact absurd (h2'.symm.trans hs2) hne.symm
    · exact ⟨hs1.trans ht2.symm, ht1.trans hs2.symm⟩
  · exact absurd (h1'.symm.trans hs1) hne

/-- In a simple graph, ordered adjacent endpoints uniquely determine a dart in `\hat{\mfrako}`. -/
theorem doubledOrient_unique_of_endpoints [G.Simple] {d₁ d₂ : (doubledGraph G).toSerreGraph.E}
    (h₁ : d₁ ∈ doubledOrient G) (h₂ : d₂ ∈ doubledOrient G)
    (hs : (doubledGraph G).toSerreGraph.src d₁ = (doubledGraph G).toSerreGraph.src d₂)
    (ht : (doubledGraph G).toSerreGraph.tgt d₁ = (doubledGraph G).toSerreGraph.tgt d₂) :
    d₁ = d₂ := by
  have hl1 : G.IsLink d₁.1.1.1 ((doubledGraph G).toSerreGraph.src d₁).1
      ((doubledGraph G).toSerreGraph.tgt d₁).1 :=
    ((doubledGraph G).toSerreGraph_isLink d₁ _ _).mpr (.inl ⟨rfl, rfl⟩)
  have hl2 : G.IsLink d₂.1.1.1 ((doubledGraph G).toSerreGraph.src d₁).1
      ((doubledGraph G).toSerreGraph.tgt d₁).1 := by
    rw [hs, ht]; exact ((doubledGraph G).toSerreGraph_isLink d₂ _ _).mpr (.inl ⟨rfl, rfl⟩)
  have he : d₁.1.1.1 = d₂.1.1.1 := hl1.eq hl2
  have heG : (⟨d₁.1.1.1, d₁.1.2.1⟩ : G.edgeSet) = ⟨d₂.1.1.1, d₂.1.2.1⟩ := Subtype.ext he
  have hne : doubledVert G (G.toSerreGraph.src (⟨d₁.1.1.1, d₁.1.2.1⟩, true)) ≠
      doubledVert G (G.toSerreGraph.tgt (⟨d₁.1.1.1, d₁.1.2.1⟩, true)) := fun h ↦
    serre_src_ne_tgt_of_loopless G (⟨d₁.1.1.1, d₁.1.2.1⟩, true)
      (Subtype.ext (congrArg Subtype.val h))
  have hb : d₁.1.1.2 = d₂.1.1.2 := by
    rcases (mem_doubledOrient_iff G d₁).mp h₁ with ⟨hb1, hs1⟩ | ⟨hb1, hs1⟩ <;>
      rcases (mem_doubledOrient_iff G d₂).mp h₂ with ⟨hb2, hs2⟩ | ⟨hb2, hs2⟩
    · exact hb1.trans hb2.symm
    · exact absurd (hs1.symm.trans (hs.trans (hs2.trans (by rw [heG])))) hne
    · exact absurd (hs1.symm.trans (hs.trans (hs2.trans (by rw [heG])))) hne.symm
    · exact hb1.trans hb2.symm
  have hedge : d₁.1 = d₂.1 := Subtype.ext (Prod.ext he hb)
  obtain ⟨e₁, b₁⟩ := d₁; obtain ⟨e₂, b₂⟩ := d₂; dsimp only at hedge; subst hedge
  have hneq : (doubledGraph G).toSerreGraph.src (e₁, b₁) ≠
      (doubledGraph G).toSerreGraph.tgt (e₁, b₁) := fun h ↦ by
    rw [← h] at hl1; exact G.not_isLoopAt e₁.1.1 _ hl1
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd (hs.trans (TauCeti.SerreGraph.src_rev (doubledGraph G).toSerreGraph (e₁, false)))
      hneq
  · exact absurd (hs.trans (TauCeti.SerreGraph.src_rev (doubledGraph G).toSerreGraph (e₁, true)))
      hneq
  · rfl

/-- Lift of a single dart in `G.toSerreGraph` to the unique `\hat{\mfrako}`-dart of `\hat{G}`. -/
noncomputable def doubledLiftArrow {a b : G.toSerreGraph.V}
    (f : Quiver.Hom (V := G.toSerreGraph.V) a b) :
    Quiver.Hom (V := (doubledGraph G).toSerreGraph.V) (doubledVert G a) (doubledVert G b) :=
  have hlink : (doubledGraph G).IsLink (f.1.1.1, !f.1.2) a.1 b.1 :=
    (G.toSerreGraph_isLink f.1 a b).mpr (.inl f.2)
  (doubledGraph G).toSerreGraphArrow ⟨(f.1.1.1, !f.1.2), ⟨f.1.1.2, trivial⟩⟩
    (doubledVert G a) (doubledVert G b) hlink

theorem doubledLiftArrow_edge {a b : G.toSerreGraph.V}
    (f : Quiver.Hom (V := G.toSerreGraph.V) a b) :
    (doubledLiftArrow G f).1.1.1 = (f.1.1.1, !f.1.2) := by
  rw [doubledLiftArrow]
  exact congrArg Subtype.val ((doubledGraph G).toSerreGraphArrow_edge _ _ _ _)

theorem doubledLiftArrow_mem_doubledOrient {a b : G.toSerreGraph.V}
    (f : Quiver.Hom (V := G.toSerreGraph.V) a b) :
    (doubledLiftArrow G f).1 ∈ doubledOrient G := by
  have hedge := doubledLiftArrow_edge G f
  have heG : (⟨(doubledLiftArrow G f).1.1.1.1, (doubledLiftArrow G f).1.1.2.1⟩ : G.edgeSet) =
      f.1.1 := Subtype.ext (congrArg Prod.fst hedge)
  rw [mem_doubledOrient_iff, heG, (doubledLiftArrow G f).2.1]
  have hf_src : a = G.toSerreGraph.src f.1 := f.2.1.symm
  obtain ⟨⟨e, b₀⟩, _⟩ := f
  cases b₀
  · refine Or.inr ⟨by simpa using congrArg Prod.snd hedge, ?_⟩
    exact (congrArg (doubledVert G) hf_src).trans
      (congrArg (doubledVert G) (TauCeti.SerreGraph.src_rev G.toSerreGraph (e, true)))
  · exact Or.inl ⟨by simpa using congrArg Prod.snd hedge, congrArg (doubledVert G) hf_src⟩

/-- Existence of a `\hat{\mfrako}`-dart from `u` to `w` whenever `G.Adj u.1 w.1`. -/
theorem exists_doubledOrient_dart_of_adj {u w : G.toSerreGraph.V} (hadj : G.Adj u.1 w.1) :
    ∃ d ∈ doubledOrient G,
      (doubledGraph G).toSerreGraph.src d = doubledVert G u ∧
        (doubledGraph G).toSerreGraph.tgt d = doubledVert G w := by
  obtain ⟨e, he⟩ := hadj; let f := G.toSerreGraphArrow ⟨e, he.edge_mem⟩ u w he
  exact ⟨(doubledLiftArrow G f).1, doubledLiftArrow_mem_doubledOrient G f,
    (doubledLiftArrow G f).2.1, (doubledLiftArrow G f).2.2⟩

/-- Lift of a walk on `G` to a `\hat{\mfrako}`-admissible walk on `\hat{G}` (`L672`). -/
noncomputable def doubledLiftPath {a : G.toSerreGraph.V} :
    ∀ {b : G.toSerreGraph.V},
      G.toSerreGraph.Path a b →
        (doubledGraph G).toSerreGraph.Path (doubledVert G a) (doubledVert G b)
  | _, .nil => .nil
  | _, .cons q f => (doubledLiftPath q).cons (doubledLiftArrow G f)

@[simp] theorem doubledLiftPath_length {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    (doubledLiftPath G p).length = p.length := by
  induction p with
  | nil => rw [doubledLiftPath]; rfl
  | cons _ _ ih => rw [doubledLiftPath]; simp [ih]

theorem doubledLiftPath_isAdmissible {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    IsAdmissible (doubledGraph G) (doubledOrient G) (doubledLiftPath G p) := by
  rw [isAdmissible_def]
  induction p with
  | nil => rw [doubledLiftPath]; simp [TauCeti.SerreGraph.Path.darts_nil]
  | cons q f ih =>
    intro d hd
    rw [doubledLiftPath, TauCeti.SerreGraph.Path.darts_cons, List.mem_append,
      List.mem_singleton] at hd
    exact hd.elim (ih d) fun h ↦ h ▸ doubledLiftArrow_mem_doubledOrient G f

@[simp] theorem pathLength_doubledLiftPath (μ : β → ℝ) {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) :
    pathLength (doubledGraph G) (doubledMetric μ) (doubledLiftPath G p) = pathLength G μ p := by
  induction p with
  | nil => rw [doubledLiftPath]; simp
  | cons _ _ ih => rw [doubledLiftPath]; simp [ih, doubledLiftArrow_edge]

@[simp] theorem doubledProjPath_doubledLiftPath [G.Simple] {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) : doubledProjPath G (doubledLiftPath G p) = p := by
  induction p with
  | nil => rw [doubledLiftPath, doubledProjPath_nil]; rfl
  | cons q f ih =>
    rw [doubledLiftPath, doubledProjPath_cons, ih]; congr 1; apply Subtype.ext
    have h1 := (doubledProjArrow G (doubledLiftArrow G f)).2; have h2 := f.2
    have he1 : (doubledProjArrow G (doubledLiftArrow G f)).1.1 = f.1.1 :=
      Subtype.ext (by rw [doubledProjArrow_edge, doubledLiftArrow_edge])
    generalize hda : (doubledProjArrow G (doubledLiftArrow G f)).1 = d1 at he1 h1
    obtain ⟨e₁, b₁⟩ := d1; obtain ⟨⟨e₂, b₂⟩, _⟩ := f; dsimp only at he1 h1 h2; subst he1
    have hne := serre_src_ne_tgt_of_loopless G (e₁, b₁)
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (h1.1.trans (h2.1.symm.trans (TauCeti.SerreGraph.src_rev G.toSerreGraph
        (e₁, false)))) hne
    · exact absurd (h1.1.trans (h2.1.symm.trans (TauCeti.SerreGraph.src_rev G.toSerreGraph
        (e₁, true)))) hne
    · rfl

/-- Lift `α ∈ C_1(\hat{G}, ℤ)` of a task matrix `Q` (`D:doubling`(iii), `L635`). -/
noncomputable def taskMatrixLift [G.Simple] [Finite E(G)] (Q : α → α → ℕ) :
    Chain1 (doubledGraph G) :=
  let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
  let _ : Finite (doubledGraph G).toSerreGraph.E :=
    inferInstanceAs (Finite (E(doubledGraph G) × Bool))
  (chainEquivOrient (doubledGraph G) (doubledOrient G) (doubledOrient_isOrientation G)).symm
    (Finsupp.ofSupportFinite
      (fun d : doubledOrient G ↦
        (Q ((doubledGraph G).toSerreGraph.src d.1).1
          ((doubledGraph G).toSerreGraph.tgt d.1).1 : ℤ))
      (Set.toFinite _))

@[simp] theorem dartDeg_taskMatrixLift_of_mem_doubledOrient [G.Simple] [Finite E(G)]
    (Q : α → α → ℕ) {d : (doubledGraph G).toSerreGraph.E} (hd : d ∈ doubledOrient G) :
    dartDeg (doubledGraph G) (taskMatrixLift G Q) d =
      (Q ((doubledGraph G).toSerreGraph.src d).1 ((doubledGraph G).toSerreGraph.tgt d).1 : ℤ) := by
  have h := chainEquivOrient_apply (doubledGraph G) (doubledOrient G)
    (doubledOrient_isOrientation G) (taskMatrixLift G Q) ⟨d, hd⟩
  rw [← h, taskMatrixLift, LinearEquiv.apply_symm_apply]; rfl

theorem dartDeg_taskMatrixLift_nonneg_of_mem_doubledOrient [G.Simple] [Finite E(G)]
    (Q : α → α → ℕ) {d : (doubledGraph G).toSerreGraph.E} (hd : d ∈ doubledOrient G) :
    0 ≤ dartDeg (doubledGraph G) (taskMatrixLift G Q) d := by
  rw [dartDeg_taskMatrixLift_of_mem_doubledOrient G Q hd]; exact Int.natCast_nonneg _

theorem mem_doubledOrient_of_dartDeg_taskMatrixLift_pos [G.Simple] [Finite E(G)]
    (Q : α → α → ℕ) {d : (doubledGraph G).toSerreGraph.E}
    (hpos : 0 < dartDeg (doubledGraph G) (taskMatrixLift G Q) d) : d ∈ doubledOrient G := by
  by_contra hnot
  have hnn := dartDeg_taskMatrixLift_nonneg_of_mem_doubledOrient G Q
    ((TauCeti.SerreGraph.IsOrientation.mem_rev_iff _ (doubledOrient_isOrientation G) d).mpr hnot)
  rw [dartDeg_rev] at hnn; omega

theorem taskMatrixLift_ne_zero [G.Simple] [Finite E(G)] {Q : α → α → ℕ}
    (hQ : IsTaskMatrix G Q) (hne : ∃ u v, 0 < Q u v) : taskMatrixLift G Q ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hne; have hadj := hQ u v huv
  obtain ⟨d, hd, hs, ht⟩ := exists_doubledOrient_dart_of_adj G (u := ⟨u, hadj.left_mem⟩)
    (w := ⟨v, hadj.right_mem⟩) hadj
  intro h0; have hdeg := dartDeg_taskMatrixLift_of_mem_doubledOrient G Q hd
  rw [h0, dartDeg_zero, hs, ht, doubledVert_val, doubledVert_val] at hdeg
  exact huv.ne' (Int.ofNat.inj hdeg.symm)

private theorem isChain_ne_rev_of_isOrientation {Γ : TauCeti.SerreGraph} {O : Set Γ.E}
    (hO : Γ.IsOrientation O) :
    ∀ ds : List Γ.E, (∀ d ∈ ds, d ∈ O) → ds.IsChain (fun d₁ d₂ ↦ d₂ ≠ Γ.rev d₁)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h => List.isChain_cons_cons.mpr
      ⟨fun heq ↦ TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO a
          (h a List.mem_cons_self) (heq ▸ h b (List.mem_cons_of_mem a List.mem_cons_self)),
        isChain_ne_rev_of_isOrientation hO (b :: t) fun x hx ↦ h x (List.mem_cons_of_mem a hx)⟩

/-- Lift any nonempty closed walk `p` at `v₀` on a simple graph `G` to a `\hat{\mfrako}`-admissible
`Circuit (doubledGraph G)` based at `doubledVert G v₀`. -/
noncomputable def liftClosedWalkToCircuit [G.Simple] {v₀ : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path v₀ v₀) (hlen : 0 < p.length) : Circuit (doubledGraph G) where
  base := doubledVert G v₀
  path := doubledLiftPath G p
  nonempty := by simpa using hlen
  cyclicallyReduced := by
    rw [TauCeti.SerreGraph.Path.isReduced_iff_isChain]
    refine isChain_ne_rev_of_isOrientation (doubledOrient_isOrientation G) _ fun d hd ↦ ?_
    rw [TauCeti.SerreGraph.Path.darts_comp, List.mem_append] at hd
    have ha := (isAdmissible_def _ _ _).mp (doubledLiftPath_isAdmissible G p)
    exact hd.elim (ha d) (ha d)

@[simp] theorem liftClosedWalkToCircuit_base [G.Simple] {v₀ : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path v₀ v₀) (hlen : 0 < p.length) :
    (liftClosedWalkToCircuit G p hlen).base = doubledVert G v₀ := by rw [liftClosedWalkToCircuit]

@[simp] theorem liftClosedWalkToCircuit_lengthMetric [G.Simple] (μ : β → ℝ)
    {v₀ : G.toSerreGraph.V} (p : G.toSerreGraph.Path v₀ v₀) (hlen : 0 < p.length) :
    (liftClosedWalkToCircuit G p hlen).lengthMetric (doubledMetric μ) = pathLength G μ p := by
  rw [Circuit.lengthMetric_def, liftClosedWalkToCircuit, pathLength_doubledLiftPath]

theorem doubledProjPath_liftClosedWalkToCircuit [G.Simple] {v₀ : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path v₀ v₀) (hlen : 0 < p.length) :
    have hb : doubledVertInv G (liftClosedWalkToCircuit G p hlen).base = v₀ := by
      rw [liftClosedWalkToCircuit_base, doubledVertInv_doubledVert]
    (doubledProjPath G (liftClosedWalkToCircuit G p hlen).path).cast hb hb = p := by
  dsimp only [liftClosedWalkToCircuit]; exact doubledProjPath_doubledLiftPath G p

theorem liftClosedWalkToCircuit_isAdmissible [G.Simple] {v₀ : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path v₀ v₀) (hlen : 0 < p.length) :
    IsAdmissible (doubledGraph G) (doubledOrient G) (liftClosedWalkToCircuit G p hlen).path := by
  rw [liftClosedWalkToCircuit]; exact doubledLiftPath_isAdmissible G p

theorem dartDeg_liftClosedWalkToCircuit_ab [G.Simple] {v₀ : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path v₀ v₀) (hlen : 0 < p.length)
    {d : (doubledGraph G).toSerreGraph.E} (hd : d ∈ doubledOrient G) :
    dartDeg (doubledGraph G) (liftClosedWalkToCircuit G p hlen).ab d =
      (walkTransitionCount G p (doubledVertInv G ((doubledGraph G).toSerreGraph.src d))
        (doubledVertInv G ((doubledGraph G).toSerreGraph.tgt d)) : ℤ) := by
  classical
  have hadm := (isAdmissible_def _ _ _).mp (doubledLiftPath_isAdmissible G p)
  have hrev_not : (doubledGraph G).toSerreGraph.rev d ∉
      TauCeti.SerreGraph.Path.darts (doubledGraph G).toSerreGraph (doubledLiftPath G p) := fun hm ↦
    TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ (doubledOrient_isOrientation G) d hd
      (hadm _ hm)
  rw [Circuit.ab_def, liftClosedWalkToCircuit, dartDeg_pathAb_eq_count,
    List.count_eq_zero.mpr hrev_not, Nat.cast_zero, sub_zero]; congr 1
  dsimp only
  have hwt : walkTransitionCount G p
      (doubledVertInv G ((doubledGraph G).toSerreGraph.src d))
      (doubledVertInv G ((doubledGraph G).toSerreGraph.tgt d)) =
      walkTransitionCount (doubledGraph G) (doubledLiftPath G p)
        ((doubledGraph G).toSerreGraph.src d) ((doubledGraph G).toSerreGraph.tgt d) := by
    have h := walkTransitionCount_doubledProjPath G (doubledLiftPath G p)
      (doubledVertInv G ((doubledGraph G).toSerreGraph.src d))
      (doubledVertInv G ((doubledGraph G).toSerreGraph.tgt d))
    simpa only [doubledProjPath_doubledLiftPath, doubledVert_doubledVertInv,
      doubledVertInv_doubledVert] using h
  rw [hwt, walkTransitionCount_eq_countP]
  have hcnt : ∀ l : List (doubledGraph G).toSerreGraph.E, (∀ x ∈ l, x ∈ doubledOrient G) →
      l.count d = l.countP fun x ↦
        decide ((doubledGraph G).toSerreGraph.src x = (doubledGraph G).toSerreGraph.src d ∧
          (doubledGraph G).toSerreGraph.tgt x = (doubledGraph G).toSerreGraph.tgt d) := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := hl x List.mem_cons_self
      rw [List.countP_cons, ← ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]
      by_cases hxd : x = d
      · subst hxd; simp [List.count_cons_self]
      · have hnot : ¬ ((doubledGraph G).toSerreGraph.src x = (doubledGraph G).toSerreGraph.src d ∧
            (doubledGraph G).toSerreGraph.tgt x = (doubledGraph G).toSerreGraph.tgt d) :=
          fun ⟨hs, ht⟩ ↦ hxd (doubledOrient_unique_of_endpoints G hx hd hs ht)
        simp [List.count_cons_of_ne hxd, hnot]
  exact hcnt _ hadm

/-- If `p` is a valid TRP walk, then `(liftClosedWalkToCircuit G p hlen).ab` lies in
`Λ_{\hat{G}}(α) ∩ H_1`. -/
theorem liftClosedWalkToCircuit_ab_mem [G.Simple] [Finite E(G)] {Q : α → α → ℕ}
    {v₀ : G.toSerreGraph.V} {p : G.toSerreGraph.Path v₀ v₀}
    (hlen : 0 < p.length) (hvalid : IsValidTrpWalk G Q v₀ p) :
    (liftClosedWalkToCircuit G p hlen).ab ∈
      chainUpperCone (doubledGraph G) (taskMatrixLift G Q) ∩ H1 (doubledGraph G) := by
  refine ⟨(chainLe_iff_dartDeg _ _ _).mpr fun d hpos ↦ ?_,
    (liftClosedWalkToCircuit G p hlen).ab_mem_H1⟩
  have hd := mem_doubledOrient_of_dartDeg_taskMatrixLift_pos G Q hpos
  rw [dartDeg_taskMatrixLift_of_mem_doubledOrient G Q hd,
    dartDeg_liftClosedWalkToCircuit_ab G p hlen hd]
  exact_mod_cast hvalid (doubledVertInv G ((doubledGraph G).toSerreGraph.src d))
    (doubledVertInv G ((doubledGraph G).toSerreGraph.tgt d))

/-- Projecting any circuit `Ĉ` on `\hat{G}` with `Ĉ^{ab} ∈ Λ_{\hat{G}}(α)` yields a valid TRP
closed walk on `G` (`L672`). -/
theorem circuitProj_isValidTrpWalk [G.Simple] [Finite E(G)] {Q : α → α → ℕ}
    (hQ : IsTaskMatrix G Q) {C : Circuit (doubledGraph G)}
    (hcone : C.ab ∈ chainUpperCone (doubledGraph G) (taskMatrixLift G Q)) :
    IsValidTrpWalk G Q (doubledVertInv G C.base) (doubledProjPath G C.path) := by
  classical
  intro u w
  by_cases hq0 : Q u.1 w.1 = 0
  · rw [hq0]; exact Nat.zero_le _
  · have hqpos : 0 < Q u.1 w.1 := Nat.pos_of_ne_zero hq0
    obtain ⟨d, hd, hs, ht⟩ := exists_doubledOrient_dart_of_adj G (hQ u.1 w.1 hqpos)
    have hdeg_pos : 0 < dartDeg (doubledGraph G) (taskMatrixLift G Q) d := by
      rw [dartDeg_taskMatrixLift_of_mem_doubledOrient G Q hd, hs, ht]; exact_mod_cast hqpos
    have hle := (chainLe_iff_dartDeg _ _ _).mp hcone d hdeg_pos
    rw [dartDeg_taskMatrixLift_of_mem_doubledOrient G Q hd, hs, ht, doubledVert_val,
      doubledVert_val, Circuit.ab_def, dartDeg_pathAb_eq_count] at hle
    have hcnt : Q u.1 w.1 ≤
        (TauCeti.SerreGraph.Path.darts (doubledGraph G).toSerreGraph C.path).count d := by omega
    rw [walkTransitionCount_doubledProjPath, walkTransitionCount_eq_countP]
    refine hcnt.trans ?_
    have hleP : ∀ l : List (doubledGraph G).toSerreGraph.E,
        l.count d ≤ l.countP fun x ↦
          decide ((doubledGraph G).toSerreGraph.src x = doubledVert G u ∧
            (doubledGraph G).toSerreGraph.tgt x = doubledVert G w) := fun l ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        by_cases hxd : x = d
        · subst hxd; rw [List.count_cons_self, List.countP_cons, decide_eq_true ⟨hs, ht⟩]
          simp only [↓reduceIte]; exact Nat.add_le_add_right ih 1
        · rw [List.count_cons_of_ne hxd, List.countP_cons]; omega
    exact hleP _

/-- Every edge of `\hat{G}` has a parallel copy, so `\hat{G}` is bridgeless (`L672`). -/
theorem doubledGraph_not_isBridge (e : β × Bool) : ¬ (doubledGraph G).IsBridge e := by
  intro hb
  obtain ⟨x, y, hlink⟩ := (doubledGraph G).exists_isLink_of_mem_edgeSet hb.mem_edgeSet
  obtain ⟨S, _, hcut, hx, hy⟩ := hb.isEdgeCut_singleton.exists_of_isLink hlink rfl
  have htwin : (e.1, !e.2) ∈ (doubledGraph G).edgeCut S :=
    ((doubledGraph G).mem_edgeCut_iff).mpr ⟨x, y, hlink, hx, hy⟩
  rw [hcut, Set.mem_singleton_iff] at htwin
  have := congrArg Prod.snd htwin; cases hb' : e.2 <;> simp [hb'] at this

theorem chainEquivOrient_symm_single (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) (d : O) (r : ℤ) :
    (chainEquivOrient G O hO).symm (Finsupp.single d r) = r • dartChain G d.1 := by
  classical
  apply ext_dartDeg G; intro d'
  have h3 := chainEquivOrient_apply G O hO
    ((chainEquivOrient G O hO).symm (Finsupp.single d r))
  by_cases hd' : d' ∈ O
  · have h4 := h3 ⟨d', hd'⟩; rw [LinearEquiv.apply_symm_apply] at h4
    rw [← h4, dartDeg_smul]
    by_cases heq : d = ⟨d', hd'⟩
    · subst heq; simp
    · have h1 : d' ≠ d.1 := fun h ↦ heq (Subtype.ext h.symm)
      have h2 : d' ≠ G.toSerreGraph.rev d.1 := fun h ↦
        TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ hO d.1 d.2 (h ▸ hd')
      rw [dartDeg_dartChain_of_ne G h1 h2, mul_zero, Finsupp.single_eq_of_ne (Ne.symm heq)]
  · have hr := (TauCeti.SerreGraph.IsOrientation.mem_rev_iff _ hO d').mpr hd'
    have h4 := h3 ⟨_, hr⟩; rw [LinearEquiv.apply_symm_apply] at h4
    rw [← neg_inj, ← dartDeg_rev, ← h4, dartDeg_smul, ← mul_neg, ← dartDeg_rev]
    by_cases heq : d = ⟨_, hr⟩
    · subst heq; simp
    · have h1 : G.toSerreGraph.rev d' ≠ d.1 := fun h ↦ heq (Subtype.ext h.symm)
      have h2 : G.toSerreGraph.rev d' ≠ G.toSerreGraph.rev d.1 := fun h ↦
        TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ hO d.1 d.2 (h ▸ hr)
      rw [dartDeg_dartChain_of_ne G h1 h2, mul_zero, Finsupp.single_eq_of_ne (Ne.symm heq)]

private noncomputable def doubledTwinDart (d : (doubledGraph G).toSerreGraph.E) :
    (doubledGraph G).toSerreGraph.E :=
  have hlink : (doubledGraph G).IsLink (d.1.1.1, !d.1.1.2)
      ((doubledGraph G).toSerreGraph.tgt d).1 ((doubledGraph G).toSerreGraph.src d).1 :=
    (((doubledGraph G).toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩)).symm
  ((doubledGraph G).toSerreGraphArrow ⟨(d.1.1.1, !d.1.1.2), ⟨d.1.2.1, trivial⟩⟩
    ((doubledGraph G).toSerreGraph.tgt d) ((doubledGraph G).toSerreGraph.src d) hlink).1

private theorem doubledTwinDart_props (d : (doubledGraph G).toSerreGraph.E) :
    (doubledGraph G).toSerreGraph.src (doubledTwinDart G d) = (doubledGraph G).toSerreGraph.tgt d ∧
    (doubledGraph G).toSerreGraph.tgt (doubledTwinDart G d) = (doubledGraph G).toSerreGraph.src d ∧
    (doubledTwinDart G d).1.1 = (d.1.1.1, !d.1.1.2) :=
  ⟨((doubledGraph G).toSerreGraphArrow _ _ _ _).2.1,
    ((doubledGraph G).toSerreGraphArrow _ _ _ _).2.2,
    congrArg Subtype.val ((doubledGraph G).toSerreGraphArrow_edge _ _ _ _)⟩

private theorem doubledTwinDart_mem [G.Loopless] {d : (doubledGraph G).toSerreGraph.E}
    (hd : d ∈ doubledOrient G) : doubledTwinDart G d ∈ doubledOrient G := by
  obtain ⟨hs_tw, _, he⟩ := doubledTwinDart_props G d
  have hf : (doubledTwinDart G d).1.1.1 = d.1.1.1 := by rw [he]
  have heG : (⟨(doubledTwinDart G d).1.1.1, (doubledTwinDart G d).1.2.1⟩ : G.edgeSet) =
      ⟨d.1.1.1, d.1.2.1⟩ := Subtype.ext hf
  have hne : doubledVert G (G.toSerreGraph.src (⟨d.1.1.1, d.1.2.1⟩, true)) ≠
      doubledVert G (G.toSerreGraph.tgt (⟨d.1.1.1, d.1.2.1⟩, true)) := fun h ↦
    serre_src_ne_tgt_of_loopless G (⟨d.1.1.1, d.1.2.1⟩, true)
      (Subtype.ext (congrArg Subtype.val h))
  rw [mem_doubledOrient_iff, heG, hs_tw]
  rcases (mem_doubledOrient_iff G d).mp hd with ⟨hb, hs⟩ | ⟨hb, hs⟩
  · refine Or.inr ⟨by simpa [hb] using congrArg Prod.snd he, ?_⟩
    rcases doubled_dart_endpoints G d with ⟨_, ht⟩ | ⟨hs', _⟩
    · exact ht
    · exact absurd (hs.symm.trans hs') hne
  · refine Or.inl ⟨by simpa [hb] using congrArg Prod.snd he, ?_⟩
    rcases doubled_dart_endpoints G d with ⟨hs', _⟩ | ⟨_, ht⟩
    · exact absurd (hs.symm.trans hs') hne.symm
    · exact ht

private theorem dartChain_add_twin_mem_H1 [G.Loopless] (d : (doubledGraph G).toSerreGraph.E) :
    dartChain (doubledGraph G) d + dartChain (doubledGraph G) (doubledTwinDart G d) ∈
      H1 (doubledGraph G) := by
  rw [mem_H1_iff]; intro v; rw [vertexDeg_add]
  obtain ⟨hs_tw, ht_tw, _⟩ := doubledTwinDart_props G d
  have hne : (doubledGraph G).toSerreGraph.src d ≠ (doubledGraph G).toSerreGraph.tgt d := fun h ↦ by
    have hl := ((doubledGraph G).toSerreGraph_isLink d _ _).mpr (.inl ⟨rfl, rfl⟩)
    rw [← h] at hl; exact G.not_isLoopAt d.1.1.1 _ hl
  have hne' : (doubledGraph G).toSerreGraph.src (doubledTwinDart G d) ≠
      (doubledGraph G).toSerreGraph.tgt (doubledTwinDart G d) := by
    rw [hs_tw, ht_tw]; exact hne.symm
  by_cases hs : (doubledGraph G).toSerreGraph.src d = v
  · rw [← hs, vertexDeg_dartChain_src_of_ne _ hne, ← ht_tw,
      vertexDeg_dartChain_tgt_of_ne _ hne']; ring
  · by_cases ht : (doubledGraph G).toSerreGraph.tgt d = v
    · rw [← ht, vertexDeg_dartChain_tgt_of_ne _ hne, ← hs_tw,
        vertexDeg_dartChain_src_of_ne _ hne']; ring
    · rw [vertexDeg_dartChain_of_ne _ hs ht,
        vertexDeg_dartChain_of_ne _ (by rwa [hs_tw]) (by rwa [ht_tw]), add_zero]

/-- For any `1`-chain `c` nonnegative on `\hat{\mfrako}`, `Λ_{\hat{G}}(c) ∩ H_1(\hat{G}, ℤ)` is
nonempty because each dart pairs with its parallel twin into a `2`-cycle (`L672`). -/
theorem doubledGraph_cone_inter_H1_nonempty_of_nonneg [G.Loopless] {c : Chain1 (doubledGraph G)}
    (hc : ∀ d ∈ doubledOrient G, 0 ≤ dartDeg (doubledGraph G) c d) :
    (chainUpperCone (doubledGraph G) c ∩ H1 (doubledGraph G)).Nonempty := by
  have hO := doubledOrient_isOrientation G
  let x := chainEquivOrient (doubledGraph G) (doubledOrient G) hO c
  let twinTerm : doubledOrient G → Chain1 (doubledGraph G) :=
    fun d ↦ dartChain (doubledGraph G) d.1 + dartChain (doubledGraph G) (doubledTwinDart G d.1)
  refine ⟨x.sum fun d val ↦ val • twinTerm d,
    (chainLe_iff_dartDeg _ _ _).mpr fun d₀ hpos ↦ ?_,
    by rw [Finsupp.sum]; exact Submodule.sum_mem _ fun d _ ↦
        Submodule.smul_mem _ _ (dartChain_add_twin_mem_H1 G d.1)⟩
  have hd₀ : d₀ ∈ doubledOrient G := by
    by_contra hnot
    have hnn := hc _ ((TauCeti.SerreGraph.IsOrientation.mem_rev_iff _ hO d₀).mpr hnot)
    rw [dartDeg_rev] at hnn; omega
  have hcx : c = x.sum fun d val ↦ val • dartChain (doubledGraph G) d.1 := by
    have h2 : ∀ y : doubledOrient G →₀ ℤ,
        (chainEquivOrient (doubledGraph G) (doubledOrient G) hO).symm y =
          y.sum fun d val ↦ val • dartChain (doubledGraph G) d.1 := fun y ↦ by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [map_add, ha, hb,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)]
      | single d r => rw [Finsupp.sum_single_index (by simp), chainEquivOrient_symm_single]
    rw [← (chainEquivOrient (doubledGraph G) (doubledOrient G) hO).symm_apply_apply c, h2 x]
  have hsplit : (x.sum fun d val ↦ val • twinTerm d) =
      c + x.sum fun d val ↦ val • dartChain (doubledGraph G) (doubledTwinDart G d.1) := by
    rw [hcx]; dsimp only [twinTerm]
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ smul_add _ _ _
  rw [hsplit, dartDeg_add]
  have hnn_sum : 0 ≤ dartDeg (doubledGraph G)
      (x.sum fun d val ↦ val • dartChain (doubledGraph G) (doubledTwinDart G d.1)) d₀ := by
    classical
    rw [Finsupp.sum]
    have hlin : ∀ (s : Finset (doubledOrient G)) (g : doubledOrient G → Chain1 (doubledGraph G)),
        dartDeg (doubledGraph G) (∑ d ∈ s, g d) d₀ = ∑ d ∈ s, dartDeg (doubledGraph G) (g d) d₀ :=
      fun s g ↦ by induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, dartDeg_add, ih, Finset.sum_insert ha]
    rw [hlin]; refine Finset.sum_nonneg fun d _ ↦ ?_; rw [dartDeg_smul]
    have hxnn : 0 ≤ x d := by dsimp only [x]; rw [chainEquivOrient_apply]; exact hc d.1 d.2
    have htnn : 0 ≤ dartDeg (doubledGraph G)
        (dartChain (doubledGraph G) (doubledTwinDart G d.1)) d₀ := by
      by_cases h1 : d₀ = doubledTwinDart G d.1
      · subst h1; rw [dartDeg_dartChain_self]; omega
      · have h2 : d₀ ≠ (doubledGraph G).toSerreGraph.rev (doubledTwinDart G d.1) := fun h ↦
          TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ hO _
            (doubledTwinDart_mem G d.2) (h ▸ hd₀)
        rw [dartDeg_dartChain_of_ne _ h1 h2]
    exact mul_nonneg hxnn htnn
  omega

/-- `Λ_{\hat{G}}(α) ∩ H_1(\hat{G}, ℤ)` is nonempty for the lift `α` of any task matrix `Q`. -/
theorem doubledGraph_cone_inter_H1_nonempty [G.Simple] [Finite E(G)] (Q : α → α → ℕ) :
    (chainUpperCone (doubledGraph G) (taskMatrixLift G Q) ∩ H1 (doubledGraph G)).Nonempty :=
  doubledGraph_cone_inter_H1_nonempty_of_nonneg G fun _ hd ↦
    dartDeg_taskMatrixLift_nonneg_of_mem_doubledOrient G Q hd

end EdgeDoubling

end Papers.arxiv_2503_09087
