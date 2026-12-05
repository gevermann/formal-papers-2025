module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.DiscreteMorse.HopfTraceFormula
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionChainMap
public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Sum.Order

/-!
# Preliminaries, Combinatorial Spheres, and Equivariant Trace Divisibility

Formalizes Section 2 preliminaries of arXiv:2511.10319 together with the paper's core definitions
and equivariant trace divisibility lemma:

- Topological sorting characterization for directed acyclic graphs (`t-tp`).
- Basis replacement for free `ℤ`-modules (`treplacement`).
- Gradient trajectory observations (`Ob2.13`).
- Combinatorial `d`-spheres (`IsFormanSphere`), vertex-pair characterization at `d = 0`, and
  deletion-collapsibility equivalence (Remark in Section 4).
- Free simplicial group actions (`HasTrivialSimplexStabilizers`), equivariant simplicial maps
  (`IsEquivariantSimplicialMap`), `ℤ_p`-combinatorial spheres (`IsZpCombinatorialSphere`), and
  divisibility of equivariant chain-map traces by `p`.

## Source correspondence

- `Hopf-trace_JV_.tex`: `t-tp` (L190), `treplacement` (L294),
  `Ob2.13` (L316), Combinatorial sphere (L149, L725), `G`-simplicial complex & equivariant map
  (L381, L413), `ℤ_p`-combinatorial sphere (L153).
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2511_10319

/-! ### 1. Topological Sorting of Directed Acyclic Graphs (`t-tp`) -/

section TopologicalSort

variable {V : Type*}

/-- A directed graph `(V, E)` contains a simple directed cycle if there is a nonempty injective
finite sequence of vertices `a₀, …, a_k` with edges `a_i → a_{i+1}` and `a_k → a₀`. -/
def HasDirectedCycle (E : V → V → Prop) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → V),
    Function.Injective a ∧ (∀ i : Fin k, E (a i.castSucc) (a i.succ)) ∧ E (a (Fin.last k)) (a 0)

/-- Definitional characterization of `HasDirectedCycle`. -/
theorem hasDirectedCycle_def (E : V → V → Prop) :
    HasDirectedCycle E ↔
      ∃ (k : ℕ) (a : Fin (k + 1) → V),
        Function.Injective a ∧ (∀ i : Fin k, E (a i.castSucc) (a i.succ)) ∧
          E (a (Fin.last k)) (a 0) :=
  Iff.rfl

/-- A directed graph `(V, E)` is acyclic if it contains no simple directed cycle. -/
def DirectedAcyclic (E : V → V → Prop) : Prop :=
  ¬ HasDirectedCycle E

/-- Definitional characterization of `DirectedAcyclic`. -/
theorem directedAcyclic_def (E : V → V → Prop) :
    DirectedAcyclic E ↔ ¬ HasDirectedCycle E :=
  Iff.rfl

private theorem exists_inj_walk_of_walk {E : V → V → Prop} {u v : V} :
    ∀ (k : ℕ) (a : Fin (k + 2) → V),
      a 0 = u → a (Fin.last (k + 1)) = v →
      (∀ i : Fin (k + 1), E (a i.castSucc) (a i.succ)) →
      ∃ (n : ℕ) (b : Fin (n + 2) → V),
        b 0 = u ∧ b (Fin.last (n + 1)) = v ∧
          (∀ i : Fin (n + 1), E (b i.castSucc) (b i.succ)) ∧
            Function.Injective (fun i : Fin (n + 1) ↦ b i.castSucc) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a ha0 hak hadj
    by_cases hinj : Function.Injective (fun i : Fin (k + 1) ↦ a i.castSucc)
    · exact ⟨k, a, ha0, hak, hadj, hinj⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      have hshort : ∀ {i j : Fin (k + 1)}, a i.castSucc = a j.castSucc → i < j →
          ∃ (n : ℕ) (b : Fin (n + 2) → V),
            b 0 = u ∧ b (Fin.last (n + 1)) = v ∧
              (∀ t : Fin (n + 1), E (b t.castSucc) (b t.succ)) ∧
                Function.Injective (fun t : Fin (n + 1) ↦ b t.castSucc) := by
        intro i j hij hlt
        let d : ℕ := (j : ℕ) - (i : ℕ)
        have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
        have hk_ge : d ≤ k := by have := j.isLt; omega
        let k' : ℕ := k - d
        have hk'_lt : k' < k := Nat.sub_lt_self hd_pos hk_ge
        let f : Fin (k' + 2) → Fin (k + 2) := fun t ↦
          Fin.mk (if (t : ℕ) ≤ (i : ℕ) then (t : ℕ) else (t : ℕ) + d) (by
            split_ifs <;> have := t.isLt <;> have := i.isLt <;> have := j.isLt <;> omega)
        refine ih k' hk'_lt (a ∘ f) ?_ ?_ fun t ↦ ?_
        · change a (f 0) = u
          have hf0 : f 0 = 0 := Fin.ext (by simp [f])
          rw [hf0, ha0]
        · change a (f (Fin.last (k' + 1))) = v
          have hfl : f (Fin.last (k' + 1)) = Fin.last (k + 1) := by
            ext; dsimp [f]; split_ifs <;> omega
          rw [hfl, hak]
        · change E (a (f t.castSucc)) (a (f t.succ))
          rcases lt_trichotomy (t : ℕ) (i : ℕ) with hti | hti | hti
          · have h1 : f t.castSucc = (⟨t, by have := t.isLt; omega⟩ : Fin (k + 1)).castSucc :=
              Fin.ext (by simp [f, Fin.val_castSucc, le_of_lt hti])
            have h2 : f t.succ = (⟨t, by have := t.isLt; omega⟩ : Fin (k + 1)).succ :=
              Fin.ext (by simp [f, Fin.val_succ, Nat.succ_le_of_lt hti])
            rw [h1, h2]
            exact hadj ⟨t, by have := t.isLt; omega⟩
          · have h1 : f t.castSucc = i.castSucc :=
              Fin.ext (by simp [f, Fin.val_castSucc, hti])
            have h2 : f t.succ = j.succ := by
              ext; dsimp [f]; split_ifs <;> omega
            rw [h1, hij, h2]
            exact hadj j
          · have ht_lt : (t : ℕ) + d < k + 1 := by have := t.isLt; omega
            have h1 : f t.castSucc = (⟨(t : ℕ) + d, ht_lt⟩ : Fin (k + 1)).castSucc := by
              ext; dsimp [f]; split_ifs <;> omega
            have h2 : f t.succ = (⟨(t : ℕ) + d, ht_lt⟩ : Fin (k + 1)).succ := by
              ext; dsimp [f]; split_ifs <;> omega
            rw [h1, h2]
            exact hadj ⟨(t : ℕ) + d, ht_lt⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hshort hij hlt
      · exact hshort hij.symm hlt

private theorem exists_simple_walk_of_transGen {E : V → V → Prop} {u v : V}
    (h : Relation.TransGen E u v) :
    ∃ (n : ℕ) (a : Fin (n + 2) → V),
      a 0 = u ∧ a (Fin.last (n + 1)) = v ∧
        (∀ i : Fin (n + 1), E (a i.castSucc) (a i.succ)) ∧
          Function.Injective (fun i : Fin (n + 1) ↦ a i.castSucc) := by
  have hex : ∀ {w : V}, Relation.TransGen E u w →
      ∃ (k : ℕ) (a : Fin (k + 2) → V),
        a 0 = u ∧ a (Fin.last (k + 1)) = w ∧
          ∀ i : Fin (k + 1), E (a i.castSucc) (a i.succ) := by
    intro w hw
    induction hw with
    | @single b huv =>
      refine ⟨0, ![u, b], rfl, rfl, fun i ↦ ?_⟩
      fin_cases i
      exact huv
    | @tail b c _ hbc ih =>
      obtain ⟨k, a, ha0, hak, hadj⟩ := ih
      refine ⟨k + 1, Fin.snoc a c, ?_, ?_, fun i ↦ ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, ha0]
      · simp only [Fin.snoc_last]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hak] using hbc
        · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hadj j
  obtain ⟨k, a, ha0, hak, hadj⟩ := hex h
  exact exists_inj_walk_of_walk k a ha0 hak hadj

/-- A digraph `(V, E)` contains a simple directed cycle if and only if some vertex has a nonempty
closed directed walk back to itself. -/
theorem hasDirectedCycle_iff_exists_transGen_self (E : V → V → Prop) :
    HasDirectedCycle E ↔ ∃ v : V, Relation.TransGen E v v := by
  constructor
  · rintro ⟨k, a, _, hadj, hlast⟩
    refine ⟨a 0, ?_⟩
    have walk : ∀ m (hm : m ≤ k),
        Relation.ReflTransGen E (a 0) (a ⟨m, Nat.lt_succ_of_le hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm
        exact Relation.ReflTransGen.tail (ih (Nat.le_of_lt hm)) (hadj ⟨m, hm⟩)
    exact Relation.TransGen.tail' (walk k le_rfl) hlast
  · rintro ⟨v, hv⟩
    obtain ⟨n, a, ha0, han, hadj, hinj⟩ := exists_simple_walk_of_transGen hv
    refine ⟨n, fun i ↦ a i.castSucc, hinj, fun i ↦ hadj i.castSucc, ?_⟩
    have hlast := hadj (Fin.last n)
    have hsucc : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := Fin.succ_last n
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [hsucc, han, ← ha0, ← h0] at hlast
    exact hlast

/-- **Topological sorting (`t-tp`)**: a directed graph `(V, E)` is acyclic if and only if it
admits a topological ordering (a strict total order `r` on `V` extending `E`). -/
theorem directedAcyclic_iff_exists_strictTotalOrder (E : V → V → Prop) :
    DirectedAcyclic E ↔ ∃ r : V → V → Prop, IsStrictTotalOrder V r ∧ ∀ a b, E a b → r a b := by
  classical
  constructor
  · intro hacyc
    have hno : ∀ v : V, ¬ Relation.TransGen E v v := by
      intro v hv
      exact hacyc ((hasDirectedCycle_iff_exists_transGen_self E).mpr ⟨v, hv⟩)
    let leRel : V → V → Prop := Relation.ReflTransGen E
    have hpo : IsPartialOrder V leRel :=
      { refl := fun _ ↦ Relation.ReflTransGen.refl
        trans := fun _ _ _ ↦ Relation.ReflTransGen.trans
        antisymm := by
          intro a b hab hba
          by_contra hne
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with h1eq | h1
          · exact hne h1eq.symm
          · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with h2eq | h2
            · exact hne h2eq
            · exact hno a (h1.trans h2) }
    obtain ⟨s, hs, hles⟩ := extend_partialOrder leRel
    let r : V → V → Prop := fun x y ↦ s x y ∧ x ≠ y
    refine ⟨r, ?_, fun a b hab ↦ ?_⟩
    · refine
        { irrefl := fun _ h ↦ h.2 rfl
          trans := fun a b c hab hbc ↦
            ⟨hs.1.1.2.1 a b c hab.1 hbc.1, fun heq ↦
              hab.2 (hs.1.2.1 a b hab.1 (heq ▸ hbc.1))⟩
          trichotomous := fun a b hnab hnba ↦ by
            rcases hs.2.1 a b with hab | hba
            · by_contra hne; exact hnab ⟨hab, hne⟩
            · by_contra hne; exact hnba ⟨hba, Ne.symm hne⟩ }
    · exact ⟨hles a b (Relation.ReflTransGen.single hab), fun heq ↦
        hno a (Relation.TransGen.single (heq ▸ hab))⟩
  · rintro ⟨r, hr, hEr⟩ ⟨k, a, hinj, hadj, hlast⟩
    obtain ⟨v, hv⟩ := (hasDirectedCycle_iff_exists_transGen_self E).mp ⟨k, a, hinj, hadj, hlast⟩
    have hrv : Relation.TransGen r v v := Relation.TransGen.mono hEr v v hv
    have hrself : ∀ {x y : V}, Relation.TransGen r x y → r x y := by
      intro x y hxy
      induction hxy with
      | single h => exact h
      | tail _ hbc ih => exact hr.trans _ _ _ ih hbc
    exact hr.irrefl v (hrself hrv)

end TopologicalSort

/-! ### 2. Basis Replacement for Free `ℤ`-Modules (`treplacement`) -/

section BasisReplacement

/-- **Replacement theorem for free `ℤ`-modules (`treplacement`)**: given a `ℤ`-basis `b` of `M`
and an element `ξ ∈ M` whose `i₀`-th coordinate is `±1`, replacing `b i₀` by `ξ` produces a new
`ℤ`-basis of `M`. -/
noncomputable def basisReplacement {ι M : Type*} [DecidableEq ι]
    [AddCommGroup M] [Module ℤ M]
    (b : Module.Basis ι ℤ M) (i₀ : ι) (ξ : M) (hunit : b.repr ξ i₀ = 1 ∨ b.repr ξ i₀ = -1) :
    Module.Basis ι ℤ M :=
  let u : ℤˣ := if b.repr ξ i₀ = 1 then 1 else -1
  b.replace i₀ ξ u (by
    rcases hunit with h1 | hm1
    · simp [u, h1]
    · simp [u, hm1])

/-- At index `i₀`, `basisReplacement` evaluates to `ξ`. -/
@[simp]
theorem basisReplacement_self {ι M : Type*} [DecidableEq ι]
    [AddCommGroup M] [Module ℤ M]
    (b : Module.Basis ι ℤ M) (i₀ : ι) (ξ : M) (hunit : b.repr ξ i₀ = 1 ∨ b.repr ξ i₀ = -1) :
    basisReplacement b i₀ ξ hunit i₀ = ξ := by
  simp [basisReplacement, Module.Basis.replace_apply]

/-- Away from `i₀`, `basisReplacement` agrees with `b`. -/
@[simp]
theorem basisReplacement_ne {ι M : Type*} [DecidableEq ι]
    [AddCommGroup M] [Module ℤ M]
    (b : Module.Basis ι ℤ M) (i₀ : ι) (ξ : M) (hunit : b.repr ξ i₀ = 1 ∨ b.repr ξ i₀ = -1)
    {i : ι} (hi : i ≠ i₀) :
    basisReplacement b i₀ ξ hunit i = b i := by
  simp [basisReplacement, Module.Basis.replace_apply, hi]

/-- Evaluation formula for `basisReplacement`. -/
theorem basisReplacement_apply {ι M : Type*} [DecidableEq ι]
    [AddCommGroup M] [Module ℤ M]
    (b : Module.Basis ι ℤ M) (i₀ : ι) (ξ : M) (hunit : b.repr ξ i₀ = 1 ∨ b.repr ξ i₀ = -1)
    (i : ι) :
    basisReplacement b i₀ ξ hunit i = if i = i₀ then ξ else b i := by
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

end BasisReplacement

/-! ### 3. Observations on Gradient Vector Fields (`Ob2.13`) -/

section Observation213

open PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- **`Ob2.13` (i)**: any sub-field `W ≤ V` of a gradient discrete vector field is gradient. -/
theorem ob2_13_i {W V : K.FormanVectorField} (hWV : W ≤ V) (hV : V.IsGradient) :
    W.IsGradient :=
  hV.mono hWV

/-- **`Ob2.13` (ii)**: if `(α, β) ∈ V.pairs` and `V` is gradient, then the trivial trajectory
`β` is the unique `V`-trajectory starting at `β` whose terminal simplex properly contains `α`. -/
theorem ob2_13_ii {V : K.FormanVectorField} (hV : V.IsGradient) {q : ℕ}
    {α β : Finset ι} (hpair : (α, β) ∈ V.pairs)
    (P : V.VTrajectory q) (hinit : P.init = β) (hfac : α ⊂ P.term) :
    P = FormanVectorField.VTrajectory.refl V (V.upper_mem hpair) (hinit ▸ (P.beta_mem 0).2) := by
  have hlen0 : P.len = 0 := by
    by_cases hαne : α.Nonempty
    · exact hV.len_eq_zero_of_init_eq_of_ssubset_term hpair
        (V.lower_mem_of_nonempty hpair hαne) hinit hfac
    · rw [Finset.not_nonempty_iff_eq_empty] at hαne
      have hβc := V.card_add_one_of_mem hpair
      have h0c := (P.beta_mem 0).2
      rw [← P.init_def, hinit] at h0c
      rw [hαne, Finset.card_empty] at hβc
      have hq0 : q = 0 := by omega
      by_contra hnz
      have hpos : 0 < P.len := Nat.pos_of_ne_zero hnz
      have hαK := (P.alpha_mem ⟨0, hpos⟩).1
      have hαcard := (P.alpha_mem ⟨0, hpos⟩).2
      have hne := (K.isRelLowerSet_faces hαK).1
      have hposc : 0 < (P.alpha ⟨0, hpos⟩).card := Finset.card_pos.mpr hne
      omega
  refine FormanVectorField.VTrajectory.ext hlen0 fun i ↦ ?_
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0
  exact hinit

/-- **`Ob2.13` (iii) (pair exclusion)**: no nontrivial `V`-trajectory starting at `β` ever
traverses `(α, β) ∈ V.pairs`. -/
theorem ob2_13_iii_not_paired {V : K.FormanVectorField} (hV : V.IsGradient) {q : ℕ}
    {α β : Finset ι} (hpair : (α, β) ∈ V.pairs)
    (P : V.VTrajectory q) (hinit : P.init = β) (i : Fin P.len) :
    (P.alpha i, P.beta i.succ) ≠ (α, β) :=
  hV.not_paired_of_init_eq hpair hinit i

/-- **`Ob2.13` (iii) (trajectory bijection)**: for `(α, β) ∈ V.pairs` in a gradient field `V`,
`V`-trajectories starting from `β` are in bijection with `(V.sdiffSingleton α β)`-trajectories
starting from `β`. -/
def ob2_13_iii_equiv {V : K.FormanVectorField} (hV : V.IsGradient) {q : ℕ}
    {α β : Finset ι} (hpair : (α, β) ∈ V.pairs) :
    {P : V.VTrajectory q // P.init = β} ≃
      {P : (V.sdiffSingleton α β).VTrajectory q // P.init = β} where
  toFun P := ⟨hV.liftSdiffSingletonOfInit hpair P.1 P.2, P.2⟩
  invFun P := ⟨P.1.mapOfLe (V.sdiffSingleton_le α β), P.2⟩
  left_inv _ := Subtype.ext (FormanVectorField.VTrajectory.ext rfl fun _ ↦ rfl)
  right_inv _ := Subtype.ext (FormanVectorField.VTrajectory.ext rfl fun _ ↦ rfl)

/-- **`Ob2.13` (iv) (unique trivial trajectory)**: for any critical `q`-simplex `σ` in a
gradient field `V`, the trivial trajectory at `σ` is the unique `V`-trajectory from `σ` to `σ`
and has weight `1`. -/
theorem ob2_13_iv [LinearOrder ι] {K₀ : _root_.AbstractSimplicialComplex ι}
    {V₀ : K₀.toPreAbstractSimplicialComplex.FormanVectorField}
    (hV : V₀.IsGradient) {q : ℕ}
    {σ : Finset ι} (hcrit : V₀.IsCritical σ) (hcard : σ.card = q + 1) :
    ∀ P : V₀.VTrajectory q, P.init = σ → P.term = σ →
      P = FormanVectorField.VTrajectory.refl V₀ hcrit.1 hcard ∧ P.weight ℤ = 1 := by
  intro P hinit hterm
  have hlen0 : P.len = 0 := by
    by_contra hnz
    exact hV P (Nat.pos_of_ne_zero hnz) (hterm.trans hinit.symm)
  have hP : P = FormanVectorField.VTrajectory.refl V₀ hcrit.1 hcard := by
    refine FormanVectorField.VTrajectory.ext hlen0 fun i ↦ ?_
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    exact hinit
  exact ⟨hP, FormanVectorField.VTrajectory.weight_refl (P := P) hlen0 ℤ⟩

/-- **`Ob2.13` (iv) (critical chain coefficient)**: for a critical `q`-cell `σ`, its coordinate
at `σ` in `σ⃗^(V)` is `1`. -/
theorem ob2_13_iv_criticalChain [LinearOrder ι] {K₀ : _root_.AbstractSimplicialComplex ι}
    {V₀ : K₀.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad₀ : V₀.IsGradient) (hfin : K₀.toPreAbstractSimplicialComplex.faces.Finite)
    {q : ℕ} {σ : Finset ι} (hcrit₀ : V₀.IsCritical σ) (hcard : σ.card = q + 1) :
    V₀.criticalChain hgrad₀ hfin ℤ q σ ⟨⟨σ, hcrit₀.1⟩, hcard⟩ = 1 :=
  V₀.criticalChain_apply_self hgrad₀ hfin ℤ hcrit₀ hcard

end Observation213

/-! ### 4. Combinatorial Spheres and Deletion-Collapsibility Equivalence -/

section CombinatorialSpheres

open PreAbstractSimplicialComplex

/-- A finite `d`-dimensional abstract simplicial complex `K` is a **combinatorial `d`-sphere**
(in Forman's sense) if it is a finite closed strong `d`-pseudomanifold admitting a gradient
discrete vector field with exactly two critical simplices, one of dimension `0` and one of
dimension `d` (required distinct so that `S^0` has exactly two vertices). -/
def IsFormanSphere {ι : Type*} (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsPseudomanifold d ∧ K.IsClosedWeakPseudomanifold d ∧ K.faces.Finite ∧
    ∃ V : K.toPreAbstractSimplicialComplex.FormanVectorField,
      V.IsGradient ∧ ∃ v τ : Finset ι,
        v.card = 1 ∧ τ.card = d + 1 ∧ v ≠ τ ∧ ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ

/-- Definitional characterization of `IsFormanSphere`. -/
theorem isFormanSphere_def {ι : Type*} (K : AbstractSimplicialComplex ι) (d : ℕ) :
    IsFormanSphere K d ↔
      K.IsPseudomanifold d ∧ K.IsClosedWeakPseudomanifold d ∧ K.faces.Finite ∧
        ∃ V : K.toPreAbstractSimplicialComplex.FormanVectorField,
          V.IsGradient ∧ ∃ v τ : Finset ι,
            v.card = 1 ∧ τ.card = d + 1 ∧ v ≠ τ ∧ ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ :=
  Iff.rfl

/-- Characterization of `IsFormanSphere`. -/
@[simp, grind =]
theorem isFormanSphere_iff {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ} :
    IsFormanSphere K d ↔
      K.IsPseudomanifold d ∧ K.IsClosedWeakPseudomanifold d ∧ K.faces.Finite ∧
        ∃ V : K.toPreAbstractSimplicialComplex.FormanVectorField,
          V.IsGradient ∧ ∃ v τ : Finset ι,
            v.card = 1 ∧ τ.card = d + 1 ∧ v ≠ τ ∧ ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ :=
  Iff.rfl

theorem IsFormanSphere.isPseudomanifold {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (h : IsFormanSphere K d) : K.IsPseudomanifold d := h.1

theorem IsFormanSphere.isClosedWeakPseudomanifold {ι : Type*} {K : AbstractSimplicialComplex ι}
    {d : ℕ} (h : IsFormanSphere K d) : K.IsClosedWeakPseudomanifold d := h.2.1

theorem IsFormanSphere.finite_faces {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (h : IsFormanSphere K d) : K.faces.Finite := h.2.2.1

theorem IsFormanSphere.isPure {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (h : IsFormanSphere K d) : K.toPreAbstractSimplicialComplex.IsPure d :=
  (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
    h.isPseudomanifold.isWeakPseudomanifold).isPure

theorem IsFormanSphere.nonempty_realizationCell {ι : Type*} {K : AbstractSimplicialComplex ι}
    {d : ℕ} (h : IsFormanSphere K d) : Nonempty (K.RealizationCell d) := by
  obtain ⟨V, _, _, τ, _, hτc, _, hcrit⟩ := h.2.2.2
  have hτK : τ ∈ K := ((hcrit τ).mpr (Or.inr rfl)).1
  exact ⟨⟨⟨τ, hτK⟩, hτc⟩⟩

/-- In any `0`-dimensional combinatorial sphere, the complex has exactly two faces (two distinct
vertices), matching `S^0`. -/
theorem IsFormanSphere.card_zero_simplices_eq_two {ι : Type*} {K : AbstractSimplicialComplex ι}
    (h : IsFormanSphere K 0) :
    ∃ v τ : Finset ι, v.card = 1 ∧ τ.card = 1 ∧ v ≠ τ ∧ K.faces = {v, τ} := by
  obtain ⟨V, _, v, τ, hvc, hτc, hne, hcrit⟩ := h.2.2.2
  refine ⟨v, τ, hvc, hτc, hne, Set.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩⟩
  · have hcard : σ.card = 1 := by
      have hle := h.isPure.card_le hσ
      have hpos : 0 < σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
      omega
    have hVcrit : V.IsCritical σ := by
      refine ⟨hσ, ?_⟩
      by_cases hpair : ∃ α β, (α, β) ∈ V.pairs ∧ (σ = α ∨ σ = β)
      · obtain ⟨α, β, hab, rfl | rfl⟩ := hpair
        · have hβc := V.card_add_one_of_mem hab
          have hβle := h.isPure.card_le (V.upper_mem hab)
          omega
        · have hαc := V.card_add_one_of_mem hab
          have hα0 : α.card = 0 := by omega
          rw [Finset.card_eq_zero.mp hα0] at hab
          exact Or.inr hab
      · push Not at hpair
        exact Or.inl hpair
    exact (hcrit σ).mp hVcrit
  · rcases hσ with rfl | rfl
    · exact ((hcrit σ).mpr (Or.inl rfl)).1
    · exact ((hcrit σ).mpr (Or.inr rfl)).1

/-- A finite `0`-dimensional combinatorial sphere has exact `RealizationCell 0` cardinality `2`. -/
theorem IsFormanSphere.card_realizationCell_zero_eq_two {ι : Type*}
    {K : AbstractSimplicialComplex ι} (h : IsFormanSphere K 0) :
    Nat.card (K.RealizationCell 0) = 2 := by
  classical
  have hfin_cell : Finite (K.RealizationCell 0) :=
    FormanVectorField.finite_realizationCell_of_finite h.finite_faces 0
  let _ : Fintype (K.RealizationCell 0) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  obtain ⟨v, τ, hvc, hτc, hne, hfaces⟩ := h.card_zero_simplices_eq_two
  have hvK : v ∈ K := by change v ∈ K.faces; rw [hfaces]; exact Set.mem_insert _ _
  have hτK : τ ∈ K := by
    change τ ∈ K.faces; rw [hfaces]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  let cv : K.RealizationCell 0 := ⟨⟨v, hvK⟩, hvc⟩
  let cτ : K.RealizationCell 0 := ⟨⟨τ, hτK⟩, hτc⟩
  have hcne : cv ≠ cτ := fun heq ↦ hne (congrArg (fun c : K.RealizationCell 0 ↦ c.1.1) heq)
  have huniv : (Finset.univ : Finset (K.RealizationCell 0)) = {cv, cτ} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hc : c.1.1 ∈ K.faces := c.1.2
    rw [hfaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with hcv | hcτ
    · exact Or.inl (Subtype.ext (Subtype.ext hcv))
    · exact Or.inr (Subtype.ext (Subtype.ext hcτ))
  rw [huniv, Finset.card_pair hcne]

/-- Lexicographic linear order on `α ⊕ β` induced by linear orders on `α` and `β` (defined as a
plain `def` rather than a global instance so it does not collide with `Sum.instLESum`). -/
@[instance_reducible]
def sumLinearOrder {α β : Type*} (hα : LinearOrder α) (hβ : LinearOrder β) :
    LinearOrder (α ⊕ β) :=
  @LinearOrder.lift' (α ⊕ β) (α ⊕ₗ β) (@Sum.Lex.linearOrder α β hα hβ) toLex
    (Equiv.injective toLex)

private def liftFormanVectorField {ι : Type*} {L K : PreAbstractSimplicialComplex ι}
    (hLK : L ≤ K) (V : L.FormanVectorField) : K.FormanVectorField where
  pairs := V.pairs
  upper_mem _ _ h := hLK (V.upper_mem h)
  lower_mem_or_empty _ _ h := (V.lower_mem_or_empty h).imp id fun hL ↦ hLK hL
  covBy _ _ h := V.covBy h
  disjoint_pairs _ _ _ _ h₁ h₂ hne := V.disjoint_pairs h₁ h₂ hne

private theorem liftFormanVectorField_isGradient {ι : Type*}
    {L K : PreAbstractSimplicialComplex ι} (hLK : L ≤ K) {V : L.FormanVectorField}
    (hgrad : V.IsGradient) : (liftFormanVectorField hLK V).IsGradient := by
  intro q P hpos hclosed
  have hP_L : ∀ i : Fin (P.len + 1), P.beta i ∈ L := by
    intro i
    cases hi : (i : ℕ) with
    | zero =>
      have hi0 : i = 0 := Fin.ext hi
      have hclosed' : P.beta (Fin.last P.len) = P.beta 0 := hclosed
      have hlast : P.beta (Fin.last P.len) ∈ L := by
        have hlt : 0 < P.len := hpos
        let idx : Fin P.len := ⟨P.len - 1, Nat.sub_lt hlt zero_lt_one⟩
        have hsucc : Fin.succ idx = Fin.last P.len :=
          Fin.ext (by simp [idx, Fin.val_last]; omega)
        rw [← hsucc]
        exact V.upper_mem (P.paired idx)
      rw [hi0, ← hclosed']
      exact hlast
    | succ k =>
      have hk : k < P.len := by have := i.isLt; omega
      have hisucc : i = Fin.succ ⟨k, hk⟩ := Fin.ext (by simp [hi])
      rw [hisucc]
      exact V.upper_mem (P.paired ⟨k, hk⟩)
  let P' : V.VTrajectory q :=
    { len := P.len, beta := P.beta, alpha := P.alpha,
      beta_mem := fun i ↦ ⟨hP_L i, (P.beta_mem i).2⟩,
      alpha_mem := fun i ↦
        ⟨V.lower_mem_of_nonempty (P.paired i) (K.isRelLowerSet_faces (P.alpha_mem i).1).1,
          (P.alpha_mem i).2⟩,
      paired := P.paired, facet := P.facet, ne_step := P.ne_step }
  exact hgrad P' hpos hclosed

/-- **Deletion-collapsibility characterization (Remark in Section 4)**: a finite closed strong
`d`-pseudomanifold `K` is a combinatorial `d`-sphere if and only if there exists a maximal simplex
`τ` of `K` such that `K \ {τ}` (`deletion K τ`) is collapsible. Holds for all `d : ℕ`. -/
theorem isFormanSphere_iff_exists_collapsible_deletion {ι : Type*}
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hp : K.IsPseudomanifold d) (hc : K.IsClosedWeakPseudomanifold d) (hfin : K.faces.Finite) :
    IsFormanSphere K d ↔
      ∃ τ : Finset ι, Maximal (· ∈ K) τ ∧
        (deletion K.toPreAbstractSimplicialComplex τ).Collapsible := by
  classical
  have hpure : K.toPreAbstractSimplicialComplex.IsPure d :=
    (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hp.isWeakPseudomanifold).isPure
  constructor
  · intro hS
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨v, τ, hvc, hτc, hne, hfaces⟩ := hS.card_zero_simplices_eq_two
      have hτK : τ ∈ K := by
        change τ ∈ K.faces; rw [hfaces]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hτmax : Maximal (· ∈ K) τ :=
        ⟨hτK, fun ω hω hτω ↦ by
          have hle := hpure.card_le hω
          exact (Finset.eq_of_subset_of_card_le hτω (by rw [hτc]; exact hle)).symm.subset⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hvc
      refine ⟨τ, hτmax, ?_⟩
      have hdel_eq : deletion K.toPreAbstractSimplicialComplex τ = point x := by
        refine SetLike.ext fun ω ↦ ?_
        rw [mem_deletion, mem_point]
        constructor
        · rintro ⟨hω, hnot⟩
          have hωf : ω ∈ K.faces := hω
          rw [hfaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hωf
          rcases hωf with rfl | rfl
          · exact hx
          · exact (hnot Subset.rfl).elim
        · rintro rfl
          have hvK : {x} ∈ K := by
            change {x} ∈ K.faces; rw [← hx, hfaces]; exact Set.mem_insert _ _
          refine ⟨hvK, fun hτsub ↦ hne ?_⟩
          have hτx : τ = {x} := Finset.eq_of_subset_of_card_le hτsub (by rw [← hx, hvc, hτc])
          exact hx.trans hτx.symm
      rw [hdel_eq]
      exact Collapsible.point x
    · obtain ⟨V, hgrad, v, τ, hvc, hτc, hne, hcrit⟩ := hS.2.2.2
      have hτK : τ ∈ K := ((hcrit τ).mpr (Or.inr rfl)).1
      have hτmax : Maximal (· ∈ K) τ :=
        ⟨hτK, fun ω hω hτω ↦ by
          have hle := hpure.card_le hω
          exact (Finset.eq_of_subset_of_card_le hτω (by rw [hτc]; exact hle)).symm.subset⟩
      have hτ_not_empty_pair : (∅, τ) ∉ V.pairs := fun hempty ↦ by
        have h1 := (V.isCritical_card_one_of_empty_mem hempty).2
        omega
      have hτ_none : ∀ α β, (α, β) ∈ V.pairs → τ ≠ α ∧ τ ≠ β := by
        have hcτ := (hcrit τ).mpr (Or.inr rfl)
        exact hcτ.2.elim id fun h ↦ (hτ_not_empty_pair h).elim
      let L := deletion K.toPreAbstractSimplicialComplex τ
      let VL : L.FormanVectorField := V.restrict L
      have hVL_pairs : VL.pairs = V.pairs := Set.ext fun ⟨a, b⟩ ↦ by
        simp only [VL, FormanVectorField.mem_restrict_pairs, L, mem_deletion,
          and_iff_left_iff_imp]
        intro hab
        refine ⟨V.upper_mem hab, fun hτb ↦ ?_⟩
        have hτeq : τ = b := Finset.eq_of_subset_of_card_le hτb (by
          rw [hτc]; exact hpure.card_le (V.upper_mem hab))
        exact (hτ_none a b hab).2 hτeq
      have hVL_grad : VL.IsGradient := by
        intro q P hpos hclosed
        let P' : V.VTrajectory q :=
          { len := P.len, beta := P.beta, alpha := P.alpha,
            beta_mem := fun i ↦ ⟨deletion_le (P.beta_mem i).1, (P.beta_mem i).2⟩,
            alpha_mem := fun i ↦ ⟨deletion_le (P.alpha_mem i).1, (P.alpha_mem i).2⟩,
            paired := fun i ↦ ((FormanVectorField.mem_restrict_pairs V L).mp (P.paired i)).1,
            facet := P.facet, ne_step := P.ne_step }
        exact hgrad P' hpos hclosed
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hvc
      have hVL_crit : ∀ σ, VL.IsCritical σ ↔ σ = {x} := fun σ ↦ by
        rw [FormanVectorField.isCritical_def, mem_deletion]
        by_cases hσK : σ ∈ K
        · have hnotτ : ¬ τ ⊆ σ ↔ σ ≠ τ :=
            ⟨fun hns heq ↦ hns (heq ▸ Subset.rfl), fun hne' hsub ↦
              hne' (le_antisymm (hτmax.2 hσK hsub) hsub)⟩
          by_cases hστ : σ = τ
          · subst hστ
            simp only [Subset.rfl, not_true_eq_false, and_false, false_and, false_iff]
            rw [← hx]
            exact hne.symm
          · have hV_iff : V.IsCritical σ ↔ σ = {x} := by
              rw [hcrit σ, hx]
              exact ⟨fun h ↦ h.elim id fun ht ↦ (hστ ht).elim, Or.inl⟩
            rw [← hV_iff, FormanVectorField.isCritical_def]
            constructor
            · rintro ⟨_, hnone | hemp⟩
              · exact ⟨hσK, Or.inl fun a b hab ↦ hnone a b (by simpa [hVL_pairs] using hab)⟩
              · exact ⟨hσK, Or.inr (by simpa [hVL_pairs] using hemp)⟩
            · rintro ⟨_, hnone | hemp⟩
              · exact ⟨⟨hσK, hnotτ.mpr hστ⟩,
                  Or.inl fun a b hab ↦ hnone a b (by simpa [hVL_pairs] using hab)⟩
              · exact ⟨⟨hσK, hnotτ.mpr hστ⟩, Or.inr (by simpa [hVL_pairs] using hemp)⟩
        · exact ⟨fun h ↦ (hσK h.1.1).elim, fun heq ↦ by
            have hvK : v ∈ K := ((hcrit v).mpr (Or.inl rfl)).1
            rw [heq, ← hx] at hσK
            exact (hσK hvK).elim⟩
      refine ⟨τ, hτmax, (collapsible_iff_exists_formanVectorField
        (hfin.subset deletion_le)).mpr ⟨VL, x, hVL_grad, hVL_crit⟩⟩
  · rintro ⟨τ, hτmax, hcol⟩
    refine ⟨hp, hc, hfin, ?_⟩
    have hτcard : τ.card = d + 1 := hpure.card_eq_of_maximal hτmax
    let L := deletion K.toPreAbstractSimplicialComplex τ
    have hLfin : L.faces.Finite := hfin.subset deletion_le
    obtain ⟨VL, x, hVLgrad, hVLcrit⟩ :=
      (collapsible_iff_exists_formanVectorField hLfin).mp hcol
    let V : K.toPreAbstractSimplicialComplex.FormanVectorField :=
      liftFormanVectorField deletion_le VL
    have hVpairs : V.pairs = VL.pairs := rfl
    have hτ_not_L : τ ∉ L := fun h ↦ (mem_deletion.mp h).2 Subset.rfl
    have hne : ({x} : Finset ι) ≠ τ := fun heq ↦ by
      have hxL : ({x} : Finset ι) ∈ L := ((hVLcrit {x}).mpr rfl).1
      exact hτ_not_L (heq ▸ hxL)
    refine ⟨V, liftFormanVectorField_isGradient deletion_le hVLgrad, {x}, τ,
      Finset.card_singleton x, hτcard, hne, fun σ ↦ ?_⟩
    by_cases hστ : σ = τ
    · subst hστ
      refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨hτmax.prop, Or.inl fun a b hab ↦ ?_⟩⟩
      change (a, b) ∈ VL.pairs at hab
      refine ⟨fun heq ↦ ?_, fun heq ↦ hτ_not_L (heq ▸ VL.upper_mem hab)⟩
      by_cases hae : a = ∅
      · rw [hae] at heq
        exact (K.isRelLowerSet_faces hτmax.prop).1.ne_empty heq
      · exact hτ_not_L (heq ▸ VL.lower_mem_of_nonempty hab (Finset.nonempty_iff_ne_empty.mpr hae))
    · have hσL_iff : σ ∈ L ↔ σ ∈ K := by
        rw [mem_deletion]
        exact ⟨And.left, fun hσK ↦ ⟨hσK, fun hsub ↦ hστ (le_antisymm (hτmax.2 hσK hsub) hsub)⟩⟩
      constructor
      · intro hVcrit
        have hVLc : VL.IsCritical σ := by
          refine ⟨hσL_iff.mpr hVcrit.1, ?_⟩
          rcases hVcrit.2 with hnone | hemp
          · exact Or.inl fun a b hab ↦ hnone a b (by simpa [hVpairs] using hab)
          · exact Or.inr (by simpa [hVpairs] using hemp)
        exact Or.inl ((hVLcrit σ).mp hVLc)
      · rintro (rfl | rfl)
        · have hVLc : VL.IsCritical {x} := (hVLcrit {x}).mpr rfl
          refine ⟨deletion_le hVLc.1, ?_⟩
          rcases hVLc.2 with hnone | hemp
          · exact Or.inl fun a b hab ↦ hnone a b (by simpa [hVpairs] using hab)
          · exact Or.inr (by simpa [hVpairs] using hemp)
        · exact (hστ rfl).elim

end CombinatorialSpheres

/-! ### 5. Free Group Actions, `ℤ_p`-Spheres, and Trace Divisibility -/

section ZpActionsAndTrace

/-- A simplicial action of a group `G` on `K` has **trivial simplex stabilizers** (and hence
acts freely on the faces of `K` and on the geometric realization) when only `1 : G` maps any
simplex of `K` onto itself. Note that in standard `ℤ_p`-combinatorial spheres like `S^1` with
3 vertices or `S^0 * S^0`, distinct vertices of a simplex do lie in the same orbit while
non-identity group elements move every simplex. -/
def HasTrivialSimplexStabilizers {ι : Type*} (K : AbstractSimplicialComplex ι)
    (G : Type*) [Group G] [MulAction G ι] : Prop :=
  ∀ (g : G) ⦃σ : Finset ι⦄, σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1

/-- Definitional characterization of `HasTrivialSimplexStabilizers`. -/
theorem hasTrivialSimplexStabilizers_def {ι : Type*} (K : AbstractSimplicialComplex ι)
    (G : Type*) [Group G] [MulAction G ι] :
    HasTrivialSimplexStabilizers K G ↔
      ∀ (g : G) ⦃σ : Finset ι⦄, σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1 :=
  Iff.rfl

/-- Trivial simplex stabilizers persist across all iterated barycentric subdivisions
`iterBd K k`. -/
theorem HasTrivialSimplexStabilizers.iterBd {ι : Type*} {K : AbstractSimplicialComplex ι}
    {G : Type*} [Group G] [MulAction G ι] [K.IsSimplicialAction G]
    (htriv : HasTrivialSimplexStabilizers K G) (k : ℕ) :
    let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex ι K k) :=
      AbstractSimplicialComplex.iterBdMulAction K G k
    HasTrivialSimplexStabilizers (AbstractSimplicialComplex.iterBd K k) G :=
  AbstractSimplicialComplex.IsSimplicialAction.eq_one_of_smul_face_eq_iterBd htriv k

/-- A simplicial map `f : K → L` between `G`-simplicial complexes is **`G`-equivariant** when
`f (g • v) = g • f v` for all `g : G` and vertices `v`. -/
def IsEquivariantSimplicialMap {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (G : Type*) [Group G] [MulAction G α] [MulAction G β] : Prop :=
  ∀ (g : G) (v : α), f (g • v) = g • f v

/-- Definitional characterization of `IsEquivariantSimplicialMap`. -/
theorem isEquivariantSimplicialMap_def {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (G : Type*) [Group G] [MulAction G α] [MulAction G β] :
    IsEquivariantSimplicialMap f G ↔ ∀ (g : G) (v : α), f (g • v) = g • f v :=
  Iff.rfl

/-- Characterization of `IsEquivariantSimplicialMap`. -/
@[simp, grind =]
theorem isEquivariantSimplicialMap_iff {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {G : Type*} [Group G] [MulAction G α] [MulAction G β]
    {f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex} :
    IsEquivariantSimplicialMap f G ↔ ∀ (g : G) (v : α), f (g • v) = g • f v :=
  Iff.rfl

/-- Vertex-equivariance implies simplex-level equivariance `f (g • σ) = g • f σ`. -/
theorem IsEquivariantSimplicialMap.image_smul {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {G : Type*}
    [Group G] [MulAction G α] [MulAction G β]
    {f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : IsEquivariantSimplicialMap f G) (g : G) (σ : Finset α) :
    (σ.map ⟨(g • ·), MulAction.injective g⟩).image f =
      (σ.image f).map ⟨(g • ·), MulAction.injective g⟩ := by
  ext y
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, (hf g v).symm⟩
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨g • v, ⟨v, hv, rfl⟩, hf g v⟩

/-- A **`ℤ_p`-combinatorial `d`-sphere** is a combinatorial `d`-sphere equipped with a prime
`p` and a simplicial `Multiplicative (ZMod p)`-action with trivial simplex stabilizers. -/
def IsZpCombinatorialSphere {ι : Type*} (p : ℕ) (K : AbstractSimplicialComplex ι) (d : ℕ)
    [MulAction (Multiplicative (ZMod p)) ι] : Prop :=
  p.Prime ∧ K.IsSimplicialAction (Multiplicative (ZMod p)) ∧
    HasTrivialSimplexStabilizers K (Multiplicative (ZMod p)) ∧ IsFormanSphere K d

/-- Definitional characterization of `IsZpCombinatorialSphere`. -/
theorem isZpCombinatorialSphere_def {ι : Type*} (p : ℕ) (K : AbstractSimplicialComplex ι)
    (d : ℕ) [MulAction (Multiplicative (ZMod p)) ι] :
    IsZpCombinatorialSphere p K d ↔
      p.Prime ∧ K.IsSimplicialAction (Multiplicative (ZMod p)) ∧
        HasTrivialSimplexStabilizers K (Multiplicative (ZMod p)) ∧ IsFormanSphere K d :=
  Iff.rfl

/-- Characterization of `IsZpCombinatorialSphere`. -/
@[simp, grind =]
theorem isZpCombinatorialSphere_iff {ι : Type*} {p : ℕ} {K : AbstractSimplicialComplex ι}
    {d : ℕ} [MulAction (Multiplicative (ZMod p)) ι] :
    IsZpCombinatorialSphere p K d ↔
      p.Prime ∧ K.IsSimplicialAction (Multiplicative (ZMod p)) ∧
        HasTrivialSimplexStabilizers K (Multiplicative (ZMod p)) ∧ IsFormanSphere K d :=
  Iff.rfl

/-- Iterated barycentric subdivision preserves `IsEquivariantSimplicialMap`. -/
theorem IsEquivariantSimplicialMap.iterBd {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {G : Type*} [Group G] [MulAction G α] [MulAction G β]
    [AbstractSimplicialComplex.IsSimplicialAction K G]
    [AbstractSimplicialComplex.IsSimplicialAction L G]
    {f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : IsEquivariantSimplicialMap f G) :
    ∀ k : ℕ,
      let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex α K k) :=
        AbstractSimplicialComplex.iterBdMulAction K G k
      let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex β L k) :=
        AbstractSimplicialComplex.iterBdMulAction L G k
      let _ := AbstractSimplicialComplex.iterBdDecidableEq L k
      IsEquivariantSimplicialMap (AbstractSimplicialComplex.iterBdMap f k) G
  | 0 => hf
  | k + 1 => by
    intro instK instL instDec g v
    let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex α K k) :=
      AbstractSimplicialComplex.iterBdMulAction K G k
    let _ : MulAction G (AbstractSimplicialComplex.iterBdVertex β L k) :=
      AbstractSimplicialComplex.iterBdMulAction L G k
    have _ : (AbstractSimplicialComplex.iterBd K k).IsSimplicialAction G :=
      AbstractSimplicialComplex.isSimplicialAction_iterBd K G k
    have _ : (AbstractSimplicialComplex.iterBd L k).IsSimplicialAction G :=
      AbstractSimplicialComplex.isSimplicialAction_iterBd L G k
    let _ := AbstractSimplicialComplex.iterBdDecidableEq L k
    apply Subtype.ext
    rw [AbstractSimplicialComplex.coe_iterBdMap_succ]
    have hsmulK : ∀ x : AbstractSimplicialComplex.iterBdVertex α K (k + 1),
        (g • x).1 = x.1.map ⟨(g • ·), MulAction.injective g⟩ := fun _ ↦ rfl
    have hsmulL : ∀ w : AbstractSimplicialComplex.iterBdVertex β L (k + 1),
        (g • w).1 = w.1.map ⟨(g • ·), MulAction.injective g⟩ := fun _ ↦ rfl
    rw [hsmulK v, hsmulL, AbstractSimplicialComplex.coe_iterBdMap_succ]
    have ih := IsEquivariantSimplicialMap.iterBd hf k
    ext y
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨AbstractSimplicialComplex.iterBdMap f k a, ⟨a, ha, rfl⟩, (ih g a).symm⟩
    · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨g • a, ⟨a, ha, rfl⟩, ih g a⟩

/-- **Equivariant trace divisibility**: if `Multiplicative (ZMod p)` (`p` prime) acts
simplicially on a finite complex `K` with trivial simplex stabilizers, then for any
`Multiplicative (ZMod p)`-equivariant `ℤ`-linear endomorphism `φ` of `C_q(K; ℤ)`, the prime `p`
divides `LinearMap.trace ℤ _ φ`. -/
theorem equivariant_chainMap_trace_dvd {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : p.Prime)
    [MulAction (Multiplicative (ZMod p)) ι]
    [K.IsSimplicialAction (Multiplicative (ZMod p))]
    (htriv : HasTrivialSimplexStabilizers K (Multiplicative (ZMod p)))
    (hfin : K.faces.Finite) (q : ℕ)
    (φ : OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (heq : ∀ g : Multiplicative (ZMod p),
      φ ∘ₗ OrderedSimplicialChain.map ℤ (K.smulSimplicialMap g) q =
        OrderedSimplicialChain.map ℤ (K.smulSimplicialMap g) q ∘ₗ φ) :
    (p : ℤ) ∣ LinearMap.trace ℤ _ φ := by
  classical
  let G := Multiplicative (ZMod p)
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hfin_cell : Finite (K.RealizationCell q) :=
    PreAbstractSimplicialComplex.FormanVectorField.finite_realizationCell_of_finite hfin q
  let _ : Fintype (K.RealizationCell q) := Fintype.ofFinite _
  let smulCell : G → K.RealizationCell q → K.RealizationCell q := fun g c ↦
    ⟨⟨c.1.1.map ⟨(g • ·), MulAction.injective g⟩,
      AbstractSimplicialComplex.IsSimplicialAction.smul_mem g c.1.2⟩,
      by rw [Finset.card_map]; exact c.2⟩
  have hsmul_one : ∀ c : K.RealizationCell q, smulCell 1 c = c := fun c ↦ by
    apply AbstractSimplicialComplex.RealizationCell.ext; ext x; simp [smulCell]
  have hsmul_mul : ∀ g₁ g₂ : G, ∀ c : K.RealizationCell q,
      smulCell (g₁ * g₂) c = smulCell g₁ (smulCell g₂ c) := fun g₁ g₂ c ↦ by
    apply AbstractSimplicialComplex.RealizationCell.ext; ext x
    simp only [smulCell, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨g₂ • a, ⟨a, ha, rfl⟩, (mul_smul g₁ g₂ a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, mul_smul g₁ g₂ a⟩
  let T : G → OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q := fun g ↦
    OrderedSimplicialChain.map ℤ (K.smulSimplicialMap g) q
  have hT_single : ∀ (g : G) (d : K.RealizationCell q),
      ∃ ε : ℤ, ε * ε = 1 ∧ T g (Finsupp.single d 1) = ε • Finsupp.single (smulCell g d) 1 := by
    intro g d
    let emb : Fin (q + 1) → ι := (K.smulSimplicialMap g) ∘ d.vertexEmbedding
    have hemb_inj : Function.Injective emb :=
      (MulAction.injective g).comp d.vertexEmbedding.injective
    have hemb_img : Finset.univ.image emb = (smulCell g d).1.1 := by
      ext y
      simp only [emb, smulCell, Function.comp_apply,
        AbstractSimplicialComplex.smulSimplicialMap_apply, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨d.vertexEmbedding i, d.vertexEmbedding_mem i, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ Finset.univ.image d.vertexEmbedding := by
          rwa [d.image_vertexEmbedding]
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
        exact ⟨i, rfl⟩
    obtain ⟨d', π, hd'⟩ :=
      AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp
        hemb_inj (hemb_img ▸ (smulCell g d).1.2)
    have hd'_eq : d' = smulCell g d := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [← d'.image_vertexEmbedding, ← hemb_img, hd']
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simp [hi]⟩, fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩⟩
    subst hd'_eq
    refine ⟨(Equiv.Perm.sign π : ℤ), by simp, ?_⟩
    change OrderedSimplicialChain.map ℤ (K.smulSimplicialMap g) q (Finsupp.single d 1) = _
    rw [OrderedSimplicialChain.map_single, one_smul]
    change OrderedSimplicialChain.tupleChain ℤ emb = _
    rw [hd', OrderedSimplicialChain.tupleChain_vertexEmbedding_comp]
    rfl
  let eps : G → K.RealizationCell q → ℤ := fun g d ↦ (hT_single g d).choose
  have heps_sq : ∀ g d, eps g d * eps g d = 1 := fun g d ↦ (hT_single g d).choose_spec.1
  have heps_eq : ∀ g d, T g (Finsupp.single d 1) = eps g d • Finsupp.single (smulCell g d) 1 :=
    fun g d ↦ (hT_single g d).choose_spec.2
  let diag : K.RealizationCell q → ℤ := fun c ↦ (φ (Finsupp.single c 1)) c
  have hdiag_inv : ∀ (g : G) (c : K.RealizationCell q), diag (smulCell g c) = diag c := by
    intro g c
    have hsingle : Finsupp.single (smulCell g c) (1 : ℤ) =
        eps g c • T g (Finsupp.single c 1) := by
      rw [heps_eq g c, smul_smul, heps_sq g c, one_smul]
    have hφ_exp : φ (Finsupp.single c 1) =
        ∑ d : K.RealizationCell q, (φ (Finsupp.single c 1) d) • Finsupp.single d (1 : ℤ) := by
      exact ((Finsupp.basisSingleOne :
        Module.Basis (K.RealizationCell q) ℤ (OrderedSimplicialChain K ℤ q)).sum_repr
        (φ (Finsupp.single c 1))).symm
    have hT_exp : T g (φ (Finsupp.single c 1)) =
        ∑ d : K.RealizationCell q,
          (φ (Finsupp.single c 1) d * eps g d) • Finsupp.single (smulCell g d) (1 : ℤ) := by
      conv_lhs => rw [hφ_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_smul, heps_eq g d, smul_smul]
    have hcomp := DFunLike.congr_fun (heq g) (Finsupp.single c 1)
    change φ (T g (Finsupp.single c 1)) = T g (φ (Finsupp.single c 1)) at hcomp
    dsimp only [diag]
    rw [hsingle, map_smul, hcomp, hT_exp, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    have hinj_smul : ∀ d : K.RealizationCell q, smulCell g d = smulCell g c → d = c := by
      intro d hd
      have hd1 := congrArg (smulCell g⁻¹) hd
      have hact : ∀ x : K.RealizationCell q, smulCell g⁻¹ (smulCell g x) = x := fun x ↦
        (hsmul_mul g⁻¹ g x).symm.trans (by rw [inv_mul_cancel, hsmul_one])
      rwa [hact d, hact c] at hd1
    rw [Finset.sum_eq_single c (fun d _ hdc ↦ by
      have hne : smulCell g d ≠ smulCell g c := fun h ↦ hdc (hinj_smul d h)
      simp [hne]) (fun h ↦ (h (Finset.mem_univ c)).elim)]
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, mul_one, smul_eq_mul]
    calc eps g c * (φ (Finsupp.single c 1) c * eps g c)
        = (eps g c * eps g c) * φ (Finsupp.single c 1) c := by ring
      _ = φ (Finsupp.single c 1) c := by rw [heps_sq g c, one_mul]
  let b : Module.Basis (K.RealizationCell q) ℤ (OrderedSimplicialChain K ℤ q) :=
    Finsupp.basisSingleOne
  rw [LinearMap.trace_eq_matrix_trace ℤ b φ]
  change (p : ℤ) ∣ ∑ c : K.RealizationCell q, LinearMap.toMatrix b b φ c c
  have htr : ∀ c : K.RealizationCell q, LinearMap.toMatrix b b φ c c = diag c := fun c ↦ by
    simp [b, LinearMap.toMatrix_apply, diag]
  simp_rw [htr]
  let actCell : MulAction G (K.RealizationCell q) :=
    { smul := smulCell, one_smul := hsmul_one, mul_smul := hsmul_mul }
  let orbRel := @MulAction.orbitRel G (K.RealizationCell q) _ actCell
  let orb := Quotient orbRel
  let mkOrb : K.RealizationCell q → orb := Quotient.mk orbRel
  rw [← Fintype.sum_equiv (Equiv.sigmaFiberEquiv mkOrb) (fun x ↦ diag x.2.1) diag fun _ ↦ rfl]
  rw [Fintype.sum_sigma]
  refine Finset.dvd_sum fun o _ ↦ ?_
  let c₀ : K.RealizationCell q := Quotient.out o
  have ho_eq : mkOrb c₀ = o := Quotient.out_eq o
  let eFiber : G ≃ {c : K.RealizationCell q // mkOrb c = o} :=
    { toFun := fun g ↦ ⟨smulCell g c₀, by
        rw [← ho_eq]
        exact Quotient.sound ⟨g, rfl⟩⟩
      invFun := fun ⟨c, hc⟩ ↦
        have hrel : orbRel c c₀ := Quotient.exact (hc.trans ho_eq.symm)
        hrel.choose
      left_inv := fun g ↦ by
        dsimp only
        have hrel : orbRel (smulCell g c₀) c₀ :=
          Quotient.exact (Quotient.sound ⟨g, rfl⟩)
        let g' := hrel.choose
        have hspec : smulCell g' c₀ = smulCell g c₀ := hrel.choose_spec
        have hface : (c₀.1.1).map ⟨((g⁻¹ * g') • ·), MulAction.injective (g⁻¹ * g')⟩ = c₀.1.1 := by
          have h1 := congrArg (fun c : K.RealizationCell q ↦ (smulCell g⁻¹ c).1.1) hspec
          have hact1 : (smulCell g⁻¹ (smulCell g c₀)).1.1 = c₀.1.1 :=
            congrArg (fun c : K.RealizationCell q ↦ c.1.1)
              ((hsmul_mul g⁻¹ g c₀).symm.trans (by rw [inv_mul_cancel, hsmul_one]))
          have hact2 : (smulCell g⁻¹ (smulCell g' c₀)).1.1 =
              c₀.1.1.map ⟨((g⁻¹ * g') • ·), MulAction.injective (g⁻¹ * g')⟩ :=
            congrArg (fun c : K.RealizationCell q ↦ c.1.1) (hsmul_mul g⁻¹ g' c₀).symm
          rw [hact2, hact1] at h1
          exact h1
        have h1 : g⁻¹ * g' = 1 := htriv (g⁻¹ * g') c₀.1.2 hface
        exact (inv_mul_eq_one.mp h1).symm
      right_inv := fun ⟨c, hc⟩ ↦ by
        apply Subtype.ext
        exact (Quotient.exact (hc.trans ho_eq.symm)).choose_spec }
  rw [← Fintype.sum_equiv eFiber (fun g ↦ diag (smulCell g c₀)) (fun x ↦ diag x.1)
    fun _ ↦ rfl]
  simp_rw [hdiag_inv _ c₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardG : Fintype.card G = p := by
    change Fintype.card (Multiplicative (ZMod p)) = p
    rw [Fintype.card_multiplicative, ZMod.card]
  rw [hcardG]
  exact dvd_mul_right (p : ℤ) (diag c₀)

end ZpActionsAndTrace

end Papers.arxiv_2511_10319
