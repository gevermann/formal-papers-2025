module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.arxiv_2503_06036.DAlgebraicTheory

import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Modifying Monads on DCPOs via Sub-O.B.D. Algebras

Formalizes Section 3 (`main.tex:266-428`) of Zhou and Li, *Some Consistent Power Constructions*
(`arXiv:2503.06036`): sub order bound dcpo algebras (sub o.b.d.algebras), their closure operator
and transfinite generation (`Proposition GenSC`), restriction and co-restriction of homomorphisms
(`Lemma RstrctandCoRstrct`), Kleisli triples and strong monads on $\mathbf{DCPO}$, the repaired
strength characterization (`Lemma EquaOfStrong`) together with a counterexample monad on
$\mathbf{DCPO}$ admitting no strength, and the main theorem modifying a monad arriving at
$\mathbf{DCPO}\mathbb{T}$ into one arriving at $\mathbf{DCPO}(\mathbb{T}, \Omega)$ while
preserving strength (`main.tex:382-427`).

## Main definitions

- `Papers.arxiv_2503_06036.IsSubObda`, `Papers.arxiv_2503_06036.subObda`: sub o.b.d.algebras
  and induced o.b.d.algebra structure (`main.tex:272-284`).
- `Papers.arxiv_2503_06036.subObdaClosure`, `Papers.arxiv_2503_06036.transfiniteClosureStep`,
  `Papers.arxiv_2503_06036.transfiniteClosure`: sub o.b.d.algebra closure and transfinite
  generation (`main.tex:299-309`).
- `Papers.arxiv_2503_06036.DcpoObj`, `Papers.arxiv_2503_06036.ScottHom`: the category
  $\mathbf{DCPO}$ (`main.tex:115`).
- `Papers.arxiv_2503_06036.DcpoKleisliTriple`, `Papers.arxiv_2503_06036.DcpoStrength`:
  Kleisli triples and strong monads on $\mathbf{DCPO}$ (`main.tex:336-357`).
- `Papers.arxiv_2503_06036.ArrivesAtTotal`, `Papers.arxiv_2503_06036.ArrivesAtObda`: Kleisli
  triples arriving at $\mathbf{DCPO}\mathbb{T}$ or $\mathbf{DCPO}(\mathbb{T}, \Omega)$
  (`main.tex:372-380`).
- `Papers.arxiv_2503_06036.modifiedKleisliTriple`: the modified Kleisli triple
  $(\mathcal{P}^*, \eta^*, \dagger^*)$ (`main.tex:382-392`).

## Main results

- `Papers.arxiv_2503_06036.isSubObda_sInter`: nonempty intersections of sub o.b.d.algebras are
  sub o.b.d.algebras (`main.tex:286-297`).
- `Papers.arxiv_2503_06036.transfiniteClosure_eq_subObdaClosure`: `Proposition GenSC`
  (`main.tex:311-323`).
- `Papers.arxiv_2503_06036.ObdaHom.restrictSubObdaClosure`: `Lemma RstrctandCoRstrct`
  (`main.tex:327-331`).
- `Papers.arxiv_2503_06036.not_all_dcpo_monads_strong`,
  `Papers.arxiv_2503_06036.strength_eq_map_pair`,
  `Papers.arxiv_2503_06036.exists_strength_iff_map_pair_scottContinuous`: counterexample to the
  unrestricted `Lemma EquaOfStrong` (`main.tex:361-369`) via $\mathcal{P}(X) = X \sqcup
  \mathrm{Disc}(X)$ together with the sharp iff characterization.
- `Papers.arxiv_2503_06036.modifiedKleisliTriple_arrivesAt`,
  `Papers.arxiv_2503_06036.modifiedKleisliTriple_strong`: Section 3 main theorem
  (`main.tex:382-427`).
-/

public section

namespace Papers.arxiv_2503_06036

open Set CategoryTheory

universe w u v

section SubObda

variable {T : DTheory.{w}} {Ω : OrderBoundSystem.{w, u} T.toDSignature}
variable {L : Type u} [PartialOrder L] [IsDcpo L]

/-- A subset `S ⊆ L` is a sub order bound dcpo algebra (sub o.b.d.algebra) of `(L, i)` iff `S` is
a subdcpo closed under `i(f)` on `Ω^f(S)` for all `f ∈ Σ₀` and under `i(g)` on `E_g(S)` for all
`g ∈ Σ₁` (`main.tex:272-274`). -/
structure IsSubObda (A : Obda T Ω L) (S : Set L) : Prop where
  /-- `S` is a subdcpo (`DirSupClosed`). -/
  dirSupClosed : DirSupClosed S
  /-- `S` is closed under every `f ∈ Σ₀` on `Ω^f(S)`. -/
  op0_closed : ∀ (f : T.Op0) (x : Fin (T.arity0 f) → S) (hx : x ∈ (Ω.bound f).pred S),
    A.op0 f (Subtype.val ∘ x) ((Ω.bound f).map_mem (h := Subtype.val) (fun _ _ h ↦ h) hx) ∈ S
  /-- `S` is closed under every `g ∈ Σ₁` on `E_g(S)`. -/
  op1_closed : ∀ (g : T.Op1) (x : Op1Input T.toDSignature S g),
    A.op1 g (x.map Subtype.val) ∈ S

/-- `Set.univ` is always a sub o.b.d.algebra. -/
theorem isSubObda_univ (A : Obda T Ω L) : IsSubObda A Set.univ :=
  ⟨DirSupClosed.univ, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Remark `SubObdaIsObda` (`main.tex:276-284`): if `S` is a sub o.b.d.algebra of `(L, i)`, then
`S` with the restricted operations is an order bound dcpo `𝕋`-algebra. -/
@[expose] def subObda (A : Obda T Ω L) {S : Set L} (hS : IsSubObda A S) :
    @Obda T Ω S inferInstance (isDcpo_subtype_of_dirSupClosed hS.dirSupClosed) :=
  let _ : IsDcpo S := isDcpo_subtype_of_dirSupClosed hS.dirSupClosed
  have hval : ScottContinuous (Subtype.val : S → L) :=
    scottContinuous_subtype_val_of_dirSupClosed hS.dirSupClosed
  let op0' : ∀ (f : T.Op0) (x : Fin (T.arity0 f) → S), x ∈ (Ω.bound f).pred S → S :=
    fun f x hx ↦ ⟨A.op0 f (Subtype.val ∘ x)
      ((Ω.bound f).map_mem (h := Subtype.val) (fun _ _ h ↦ h) hx), hS.op0_closed f x hx⟩
  let op1' : ∀ g : T.Op1, Op1Input T.toDSignature S g → S :=
    fun g x ↦ ⟨A.op1 g (x.map Subtype.val), hS.op1_closed g x⟩
  { op0 := op0'
    op0_scott := fun f d hd hne hdir a ha hlub ↦ by
      have hd' : (fun x : Fin (T.arity0 f) → S ↦ Subtype.val ∘ x) '' d ⊆ (Ω.bound f).pred L := by
        rintro _ ⟨x, hx, rfl⟩
        exact (Ω.bound f).map_mem (h := Subtype.val) (fun _ _ h ↦ h) (hd hx)
      have ha' : Subtype.val ∘ a ∈ (Ω.bound f).pred L :=
        (Ω.bound f).map_mem (h := Subtype.val) (fun _ _ h ↦ h) ha
      have hlub' : IsLUB ((fun x : Fin (T.arity0 f) → S ↦ Subtype.val ∘ x) '' d)
          (Subtype.val ∘ a) :=
        isLUB_pi.mpr fun k ↦ by
          have hk := hval (hne.image fun x : Fin (T.arity0 f) → S ↦ x k)
            (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h k)) ((isLUB_pi.mp hlub) k)
          convert hk using 1
          · ext y; simp only [mem_image, Function.comp_apply, exists_exists_and_eq_and]
          · rfl
      have hA := A.op0_scott f hd' (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ h k ↦ h k)) ha' hlub'
      refine ⟨by
        rintro _ ⟨x, hx, rfl⟩
        exact hA.1 ⟨Subtype.val ∘ x, ⟨x, hx, rfl⟩, rfl⟩,
        fun u hu ↦ hA.2 ?_⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hu ⟨x, hx, rfl⟩
    op1 := op1'
    op1_scott := fun g d hne hdir a hlub ↦ by
      have hlub' := Op1Input.map_scottContinuous (S := T.toDSignature) (g := g)
        hval hne hdir hlub
      have hA := A.op1_scott g (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦
          Op1Input.map_mono (S := T.toDSignature) (g := g) (h := Subtype.val)
            (fun _ _ hle ↦ hle) h)) hlub'
      refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hA.1 ⟨_, ⟨x, hx, rfl⟩, rfl⟩,
        fun u hu ↦ hA.2 (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hu ⟨x, hx, rfl⟩)⟩
    skipped_laws := by
      have heval : ∀ (ρ : ℕ → S) {t v}, EvalRel Ω op0' op1' ρ t v →
          EvalRel Ω A.op0 A.op1 (Subtype.val ∘ ρ) t v.1 := by
        intro ρ t v hv
        induction hv with
        | var n => exact .var n
        | op0 f args vals _ hmem ih =>
          exact .op0 f args (Subtype.val ∘ vals) ih
            ((Ω.bound f).map_mem (h := Subtype.val) (fun _ _ h ↦ h) hmem)
        | op1 g pvals subs cvals _ ih =>
          exact .op1 g pvals subs (fun k hk ↦ (cvals k hk).1) ih
      intro t₁ t₂ h ρ v₁ v₂ hv₁ hv₂
      exact A.skipped_laws h (Subtype.val ∘ ρ) (heval ρ hv₁) (heval ρ hv₂) }

/-- The inclusion of a sub o.b.d.algebra is a homomorphism in `DCPO(𝕋, Ω)`. -/
def subObdaInclusion (A : Obda T Ω L) {S : Set L} (hS : IsSubObda A S) :
    @ObdaHom T Ω S L inferInstance (isDcpo_subtype_of_dirSupClosed hS.dirSupClosed) _ _
      (subObda A hS) A :=
  let _ : IsDcpo S := isDcpo_subtype_of_dirSupClosed hS.dirSupClosed
  { toFun := Subtype.val
    scottContinuous := scottContinuous_subtype_val_of_dirSupClosed hS.dirSupClosed
    map_op0 := fun _ _ _ ↦ rfl
    map_op1 := fun _ _ ↦ rfl }

/-- Proposition (`main.tex:286-297`): arbitrary intersections of sub o.b.d.algebras are
sub o.b.d.algebras. -/
theorem isSubObda_sInter (A : Obda T Ω L) {ℱ : Set (Set L)}
    (hℱ : ∀ S ∈ ℱ, IsSubObda A S) : IsSubObda A (⋂₀ ℱ) := by
  refine ⟨DirSupClosed.sInter fun S hS ↦ (hℱ S hS).dirSupClosed, ?_, ?_⟩
  · intro f x hx S hS
    let inc : (⋂₀ ℱ : Set L) → S := fun a ↦ ⟨a.1, a.2 S hS⟩
    have hinc : Monotone inc := fun _ _ h ↦ h
    have hxS : inc ∘ x ∈ (Ω.bound f).pred S := (Ω.bound f).map_mem hinc hx
    exact (hℱ S hS).op0_closed f (inc ∘ x) hxS
  · intro g x S hS
    let inc : (⋂₀ ℱ : Set L) → S := fun a ↦ ⟨a.1, a.2 S hS⟩
    exact (hℱ S hS).op1_closed g (x.map inc)

/-- The sub o.b.d.algebra closure `cl^{(𝕋, Ω)}_{(L, i)}(S)`: the least sub o.b.d.algebra of
`(L, i)` containing `S` (`main.tex:299`). -/
def subObdaClosure (A : Obda T Ω L) (S : Set L) : Set L :=
  ⋂₀ { K : Set L | IsSubObda A K ∧ S ⊆ K }

/-- `S` is contained in its sub o.b.d.algebra closure. -/
theorem subset_subObdaClosure (A : Obda T Ω L) (S : Set L) : S ⊆ subObdaClosure A S :=
  subset_sInter fun _ h ↦ h.2

/-- `subObdaClosure A S` is a sub o.b.d.algebra. -/
theorem isSubObda_subObdaClosure (A : Obda T Ω L) (S : Set L) :
    IsSubObda A (subObdaClosure A S) :=
  isSubObda_sInter A fun _ h ↦ h.1

/-- Minimality of `subObdaClosure A S`. -/
theorem subObdaClosure_minimal (A : Obda T Ω L) {S K : Set L}
    (hSK : S ⊆ K) (hK : IsSubObda A K) : subObdaClosure A S ⊆ K :=
  sInter_subset_of_mem ⟨hK, hSK⟩

/-- Monotonicity of `subObdaClosure`. -/
theorem subObdaClosure_mono (A : Obda T Ω L) {S₁ S₂ : Set L} (h : S₁ ⊆ S₂) :
    subObdaClosure A S₁ ⊆ subObdaClosure A S₂ :=
  subObdaClosure_minimal A (h.trans (subset_subObdaClosure A S₂)) (isSubObda_subObdaClosure A S₂)

/-- One-step algebraic expansion `B ∪ B₁ ∪ B₂` followed by `𝒟_s` (`main.tex:305-307`). -/
def obdaOneStep (A : Obda T Ω L) (B : Set L) : Set L :=
  dirSupImage
    (B ∪
      { y | ∃ (g : T.Op1) (x : Op1Input T.toDSignature B g), A.op1 g (x.map Subtype.val) = y } ∪
      { y | ∃ (f : T.Op0) (x : Fin (T.arity0 f) → B) (hx : x ∈ (Ω.bound f).pred B),
        A.op0 f (Subtype.val ∘ x)
          ((Ω.bound f).map_mem (h := Subtype.val) (fun _ _ h ↦ h) hx) = y })

/-- `B ⊆ obdaOneStep A B`. -/
theorem subset_obdaOneStep (A : Obda T Ω L) (B : Set L) : B ⊆ obdaOneStep A B :=
  (subset_union_left.trans subset_union_left).trans (subset_dirSupImage _)

/-- `obdaOneStep A` preserves any sub o.b.d.algebra `K`. -/
theorem obdaOneStep_subset_of_isSubObda (A : Obda T Ω L) {B K : Set L}
    (hBK : B ⊆ K) (hK : IsSubObda A K) : obdaOneStep A B ⊆ K := by
  rw [obdaOneStep, ← dirSupImage_eq_self_of_dirSupClosed hK.dirSupClosed]
  refine dirSupImage_mono ?_
  rintro y ((hy | ⟨g, x, rfl⟩) | ⟨f, x, hx, rfl⟩)
  · exact hBK hy
  · let inc : B → K := fun a ↦ ⟨a.1, hBK a.2⟩
    exact hK.op1_closed g (x.map inc)
  · let inc : B → K := fun a ↦ ⟨a.1, hBK a.2⟩
    have hinc : Monotone inc := fun _ _ h ↦ h
    exact hK.op0_closed f (inc ∘ x) ((Ω.bound f).map_mem hinc hx)

/-- Transfinite sequence `S^α` (`main.tex:303-307`): `S^0 = S`, and for `α > 0`,
`S^α = 𝒟_s(S^α_0 ∪ S^α_1 ∪ S^α_2)` where `S^α_0 = ⋃_{β < α} S^β`. -/
noncomputable def transfiniteClosureStep (A : Obda T Ω L) (S : Set L) :
    Ordinal.{u} → Set L :=
  WellFounded.fix Ordinal.lt_wf fun α rec ↦
    if _ : α = 0 then S
    else obdaOneStep A (⋃ β : { β // β < α }, rec β.1 β.2)

/-- Equation at `α = 0`: `S^0 = S` (`main.tex:303`). -/
theorem transfiniteClosureStep_zero (A : Obda T Ω L) (S : Set L) :
    transfiniteClosureStep A S 0 = S := by
  rw [transfiniteClosureStep, WellFounded.fix_eq]
  simp

/-- Equation for `α > 0`: `S^α = obdaOneStep A (⋃_{β < α} S^β)` (`main.tex:304-307`). -/
theorem transfiniteClosureStep_of_ne_zero (A : Obda T Ω L) (S : Set L) {α : Ordinal.{u}}
    (hα : α ≠ 0) :
    transfiniteClosureStep A S α =
      obdaOneStep A (⋃ β : { β // β < α }, transfiniteClosureStep A S β.1) := by
  rw [transfiniteClosureStep, WellFounded.fix_eq]
  simp [hα]

/-- Monotonicity of `transfiniteClosureStep` in the ordinal index. -/
theorem transfiniteClosureStep_mono (A : Obda T Ω L) (S : Set L) :
    Monotone (transfiniteClosureStep A S) := by
  intro β α hβα
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact Subset.rfl
  · have hα : α ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    rw [transfiniteClosureStep_of_ne_zero A S hα]
    exact (subset_iUnion (fun γ : { γ // γ < α } ↦ transfiniteClosureStep A S γ.1) ⟨β, hlt⟩).trans
      (subset_obdaOneStep A _)

/-- Every step `S^α` is contained in `cl(S)`. -/
theorem transfiniteClosureStep_subset_closure (A : Obda T Ω L) (S : Set L) (α : Ordinal.{u}) :
    transfiniteClosureStep A S α ⊆ subObdaClosure A S := by
  refine Ordinal.lt_wf.induction
    (motive := fun o ↦ transfiniteClosureStep A S o ⊆ subObdaClosure A S) α fun o ih ↦ ?_
  by_cases ho : o = 0
  · subst ho; rw [transfiniteClosureStep_zero]; exact subset_subObdaClosure A S
  · rw [transfiniteClosureStep_of_ne_zero A S ho]
    refine obdaOneStep_subset_of_isSubObda A ?_ (isSubObda_subObdaClosure A S)
    exact iUnion_subset fun β ↦ ih β.1 β.2

/-- The transfinite union `S^* = ⋃_{α ∈ ORD} S^α` (`main.tex:308`). -/
def transfiniteClosure (A : Obda T Ω L) (S : Set L) : Set L :=
  { x | ∃ α : Ordinal.{u}, x ∈ transfiniteClosureStep A S α }

/-- Proposition `GenSC` (`main.tex:311-323`): `S^* = cl^{(𝕋, Ω)}_{(L, i)}(S)`. -/
theorem transfiniteClosure_eq_subObdaClosure (A : Obda T Ω L) (S : Set L) :
    transfiniteClosure A S = subObdaClosure A S := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨α, hx⟩
    exact transfiniteClosureStep_subset_closure A S α hx
  · -- By Hartogs/cardinality, the increasing sequence `α ↦ S^α` in `Set L` must stabilize.
    have hstab : ∃ α : Ordinal.{u},
        transfiniteClosureStep A S α = transfiniteClosureStep A S (Order.succ α) := by
      by_contra hno
      push Not at hno
      let κ : Ordinal.{u} := (Order.succ (Cardinal.mk L)).ord
      let emb : κ.ToType ≃o Set.Iio κ := (Ordinal.ToType.mk (o := κ)).symm
      have hpick : ∀ i : κ.ToType, ∃ x : L,
          x ∈ transfiniteClosureStep A S (Order.succ (emb i).1) ∧
          x ∉ transfiniteClosureStep A S (emb i).1 := by
        intro i
        have hne := hno (emb i).1
        have hsub := transfiniteClosureStep_mono A S (Order.le_succ (emb i).1)
        by_contra hnot
        push Not at hnot
        exact hne (Subset.antisymm hsub fun x hx ↦ hnot x hx)
      let f : κ.ToType → L := fun i ↦ (hpick i).choose
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have hlt_or : (emb i).1 < (emb j).1 ∨ (emb j).1 < (emb i).1 := by
          rcases lt_trichotomy (emb i).1 (emb j).1 with h | h | h
          · exact Or.inl h
          · exact False.elim (hne (emb.injective (Subtype.ext h)))
          · exact Or.inr h
        rcases hlt_or with hlt | hlt
        · have h1 : f i ∈ transfiniteClosureStep A S (Order.succ (emb i).1) :=
            (hpick i).choose_spec.1
          have h2 : f i ∈ transfiniteClosureStep A S (emb j).1 :=
            transfiniteClosureStep_mono A S (Order.succ_le_of_lt hlt) h1
          rw [hij] at h2
          exact (hpick j).choose_spec.2 h2
        · have h1 : f j ∈ transfiniteClosureStep A S (Order.succ (emb j).1) :=
            (hpick j).choose_spec.1
          have h2 : f j ∈ transfiniteClosureStep A S (emb i).1 :=
            transfiniteClosureStep_mono A S (Order.succ_le_of_lt hlt) h1
          rw [← hij] at h2
          exact (hpick i).choose_spec.2 h2
      have hcard_le : Cardinal.mk κ.ToType ≤ Cardinal.mk L :=
        Cardinal.mk_le_of_injective hinj
      rw [Cardinal.mk_ord_toType] at hcard_le
      exact not_lt_of_ge hcard_le (Order.lt_succ (Cardinal.mk L))
    obtain ⟨α, hα⟩ := hstab
    have hsub_union : transfiniteClosureStep A S α ⊆
        ⋃ β : { β // β < Order.succ α }, transfiniteClosureStep A S β.1 :=
      subset_iUnion (fun β : { β // β < Order.succ α } ↦ transfiniteClosureStep A S β.1)
        ⟨α, Order.lt_succ α⟩
    have hunion_eq : (⋃ β : { β // β < Order.succ α }, transfiniteClosureStep A S β.1) =
        transfiniteClosureStep A S α := by
      refine Subset.antisymm (iUnion_subset fun β ↦ ?_) hsub_union
      exact transfiniteClosureStep_mono A S (Order.lt_succ_iff.mp β.2)
    have hstep_eq : obdaOneStep A (transfiniteClosureStep A S α) =
        transfiniteClosureStep A S α := by
      have hne0 : Order.succ α ≠ 0 := by
        intro h0
        have := Order.lt_succ α
        rw [h0] at this
        exact not_lt_bot this
      have h1 := transfiniteClosureStep_of_ne_zero A S hne0
      rw [hunion_eq] at h1
      exact h1.symm.trans hα.symm
    have hisSub : IsSubObda A (transfiniteClosureStep A S α) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [dirSupClosed_iff_dirSupImage_subset]
        have hsub : dirSupImage (transfiniteClosureStep A S α) ⊆
            obdaOneStep A (transfiniteClosureStep A S α) :=
          dirSupImage_mono (subset_union_left.trans subset_union_left)
        exact hsub.trans hstep_eq.subset
      · intro f x hx
        exact hstep_eq.subset (subset_dirSupImage _ (Or.inr ⟨f, x, hx, rfl⟩))
      · intro g x
        exact hstep_eq.subset (subset_dirSupImage _ (Or.inl (Or.inr ⟨g, x, rfl⟩)))
    have hSsub : S ⊆ transfiniteClosureStep A S α :=
      (transfiniteClosureStep_zero A S).symm.subset.trans
        (transfiniteClosureStep_mono A S (OrderBot.bot_le α))
    have hcl_sub : subObdaClosure A S ⊆ transfiniteClosureStep A S α :=
      subObdaClosure_minimal A hSsub hisSub
    exact hcl_sub.trans fun x hx ↦ ⟨α, hx⟩

/-- Lemma `RstrctandCoRstrct` (part 1, `main.tex:327-331`): a homomorphism `f : (P, i) → (Q, j)`
maps `cl_{(P, i)}(S)` into `cl_{(Q, j)}(f(S))`. -/
theorem ObdaHom.mapsTo_subObdaClosure {P Q : Type u} [PartialOrder P] [IsDcpo P]
    [PartialOrder Q] [IsDcpo Q] {A : Obda T Ω P} {B : Obda T Ω Q}
    (f : ObdaHom A B) (S : Set P) :
    MapsTo f (subObdaClosure A S) (subObdaClosure B (f '' S)) := by
  have hpre : IsSubObda A (f ⁻¹' subObdaClosure B (f '' S)) := by
    have hclB := isSubObda_subObdaClosure B (f '' S)
    refine ⟨?_, ?_, ?_⟩
    · intro d hd hne hdir a ha
      have hfd := f.scottContinuous hne hdir ha
      exact hclB.dirSupClosed (image_subset_iff.mpr hd) (hne.image f)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ f.scottContinuous.monotone h)) hfd
    · intro op x hx
      change f.toFun (A.op0 op (Subtype.val ∘ x) _) ∈ subObdaClosure B (f '' S)
      rw [f.map_op0]
      let g : (f ⁻¹' subObdaClosure B (f '' S) : Set P) → subObdaClosure B (f '' S) :=
        fun a ↦ ⟨f a.1, a.2⟩
      have hg : Monotone g := fun _ _ h ↦ f.scottContinuous.monotone h
      exact hclB.op0_closed op (g ∘ x) ((Ω.bound op).map_mem hg hx)
    · intro op x
      change f.toFun (A.op1 op (x.map Subtype.val)) ∈ subObdaClosure B (f '' S)
      rw [f.map_op1]
      let g : (f ⁻¹' subObdaClosure B (f '' S) : Set P) → subObdaClosure B (f '' S) :=
        fun a ↦ ⟨f a.1, a.2⟩
      exact hclB.op1_closed op (x.map g)
  have hS : S ⊆ f ⁻¹' subObdaClosure B (f '' S) :=
    fun x hx ↦ subset_subObdaClosure B (f '' S) ⟨x, hx, rfl⟩
  exact subObdaClosure_minimal A hS hpre

/-- Lemma `RstrctandCoRstrct` (part 2, `main.tex:327-331`): the restriction and co-restriction
`f|°_° : cl_{(P, i)}(S) → cl_{(Q, j)}(f(S))` is a well-defined morphism of `DCPO(𝕋, Ω)`. -/
def ObdaHom.restrictSubObdaClosure {P Q : Type u} [PartialOrder P] [IsDcpo P]
    [PartialOrder Q] [IsDcpo Q] {A : Obda T Ω P} {B : Obda T Ω Q}
    (f : ObdaHom A B) (S : Set P) :
    @ObdaHom T Ω (subObdaClosure A S) (subObdaClosure B (f '' S))
      inferInstance (isDcpo_subtype_of_dirSupClosed (isSubObda_subObdaClosure A S).dirSupClosed)
      inferInstance
      (isDcpo_subtype_of_dirSupClosed (isSubObda_subObdaClosure B (f '' S)).dirSupClosed)
      (subObda A (isSubObda_subObdaClosure A S))
      (subObda B (isSubObda_subObdaClosure B (f '' S))) :=
  let _ : IsDcpo (subObdaClosure A S) :=
    isDcpo_subtype_of_dirSupClosed (isSubObda_subObdaClosure A S).dirSupClosed
  let _ : IsDcpo (subObdaClosure B (f '' S)) :=
    isDcpo_subtype_of_dirSupClosed (isSubObda_subObdaClosure B (f '' S)).dirSupClosed
  { toFun := fun x ↦ ⟨f x.1, f.mapsTo_subObdaClosure S x.2⟩
    scottContinuous :=
      scottContinuous_codRestrict_of_dirSupClosed
        ((scottContinuous_subtype_val_of_dirSupClosed
          (isSubObda_subObdaClosure A S).dirSupClosed).comp f.scottContinuous)
        (fun x ↦ f.mapsTo_subObdaClosure S x.2)
    map_op0 := fun op x _ ↦ Subtype.ext (f.map_op0 op (Subtype.val ∘ x) _)
    map_op1 := fun op x ↦ Subtype.ext (f.map_op1 op (x.map Subtype.val)) }

end SubObda

section DcpoCategoryAndMonads

/-- An object of the category `DCPO`: a type equipped with a `PartialOrder` and `IsDcpo`
(`main.tex:115`). -/
structure DcpoObj : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  partialOrder : PartialOrder carrier
  /-- Dcpo property of `carrier`. -/
  isDcpo : @IsDcpo carrier partialOrder

attribute [instance] DcpoObj.partialOrder DcpoObj.isDcpo

instance : CoeSort DcpoObj.{u} (Type u) := ⟨DcpoObj.carrier⟩

/-- Construct a `DcpoObj` from a type with `[PartialOrder α]` and `[IsDcpo α]`. -/
@[expose] def DcpoObj.of (α : Type u) [PartialOrder α] [IsDcpo α] : DcpoObj.{u} :=
  ⟨α, inferInstance, inferInstance⟩

/-- Terminal object `1` in `DCPO`. -/
@[expose] def DcpoObj.unit : DcpoObj.{u} := DcpoObj.of PUnit.{u + 1}

/-- Binary product `A × B` in `DCPO` (`main.tex:119`). -/
@[expose] def DcpoObj.prod (A B : DcpoObj.{u}) : DcpoObj.{u} := DcpoObj.of (A × B)

/-- A morphism in `DCPO`: a Scott-continuous map (`main.tex:114-115`). -/
@[ext]
structure ScottHom (A B : DcpoObj.{u}) : Type u where
  /-- Underlying function. -/
  toFun : A → B
  /-- Scott continuity. -/
  scottContinuous : ScottContinuous toFun

instance {A B : DcpoObj.{u}} : FunLike (ScottHom A B) A B where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

/-- Identity morphism in `DCPO`. -/
@[expose] def ScottHom.id (A : DcpoObj.{u}) : ScottHom A A := ⟨_root_.id, ScottContinuous.id⟩

/-- Composition of morphisms in `DCPO`. -/
@[expose] def ScottHom.comp {A B C : DcpoObj.{u}} (g : ScottHom B C) (f : ScottHom A B) :
    ScottHom A C :=
  ⟨g.toFun ∘ f.toFun, f.scottContinuous.comp g.scottContinuous⟩

/-- Product of two morphisms in `DCPO` (`main.tex:119`). -/
@[expose] def ScottHom.prodMap {A B C D : DcpoObj.{u}} (f : ScottHom A C) (g : ScottHom B D) :
    ScottHom (A.prod B) (C.prod D) :=
  ⟨Prod.map f.toFun g.toFun,
   (ScottContinuous.fst.comp f.scottContinuous).prodMk (ScottContinuous.snd.comp g.scottContinuous)⟩

/-- Left unitor `r_A : 1 × A → A` in `DCPO` (`main.tex:351`). -/
@[expose] def ScottHom.leftUnitor (A : DcpoObj.{u}) : ScottHom (DcpoObj.unit.prod A) A :=
  ⟨Prod.snd, ScottContinuous.snd⟩

/-- Associator `a_{A,B,C} : (A × B) × C → A × (B × C)` in `DCPO` (`main.tex:352`). -/
@[expose] def ScottHom.assoc (A B C : DcpoObj.{u}) :
    ScottHom ((A.prod B).prod C) (A.prod (B.prod C)) :=
  ⟨fun p ↦ (p.1.1, (p.1.2, p.2)),
   (ScottContinuous.fst.comp ScottContinuous.fst).prodMk
     ((ScottContinuous.fst.comp ScottContinuous.snd).prodMk ScottContinuous.snd)⟩

/-- Section `λ b. (a, b) : B → A × B` in `DCPO` (`main.tex:368`). -/
@[expose] def ScottHom.pairLeft {A B : DcpoObj.{u}} (a : A) : ScottHom B (A.prod B) :=
  ⟨fun b ↦ (a, b), (ScottContinuous.const a).prodMk ScottContinuous.id⟩

instance instCategoryDcpoObj : Category.{u, u + 1} DcpoObj.{u} where
  Hom := ScottHom
  id := ScottHom.id
  comp f g := ScottHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A Kleisli triple `(𝒫, η, †)` on `DCPO` (`main.tex:336-341`). -/
structure DcpoKleisliTriple : Type (u + 1) where
  /-- Object map `𝒫`. -/
  obj : DcpoObj.{u} → DcpoObj.{u}
  /-- Unit `η_A : A → 𝒫 A`. -/
  eta : ∀ A : DcpoObj.{u}, ScottHom A (obj A)
  /-- Kleisli extension `f† : 𝒫 A → 𝒫 B` for `f : A → 𝒫 B`. -/
  ext : ∀ {A B : DcpoObj.{u}}, ScottHom A (obj B) → ScottHom (obj A) (obj B)
  /-- Law (i): `η_A† = id_{𝒫 A}` (`main.tex:338`). -/
  ext_eta : ∀ A : DcpoObj.{u}, ext (eta A) = ScottHom.id (obj A)
  /-- Law (ii): `f† ∘ η_A = f` (`main.tex:339`). -/
  ext_comp_eta : ∀ {A B : DcpoObj.{u}} (f : ScottHom A (obj B)),
    (ext f).comp (eta A) = f
  /-- Law (iii): `f† ∘ g† = (f† ∘ g)†` (`main.tex:340`). -/
  ext_comp : ∀ {A B C : DcpoObj.{u}} (f : ScottHom B (obj C)) (g : ScottHom A (obj B)),
    (ext f).comp (ext g) = ext ((ext f).comp g)

/-- Functorial action `𝒫(f) = (η_B ∘ f)†` of a Kleisli triple (`main.tex:343`). -/
@[expose] def DcpoKleisliTriple.map (P : DcpoKleisliTriple.{u}) {A B : DcpoObj.{u}}
    (f : ScottHom A B) : ScottHom (P.obj A) (P.obj B) :=
  P.ext ((P.eta B).comp f)

/-- Multiplication `μ_A = (id_{𝒫 A})†` of a Kleisli triple (`main.tex:343`). -/
@[expose] def DcpoKleisliTriple.mu (P : DcpoKleisliTriple.{u}) (A : DcpoObj.{u}) :
    ScottHom (P.obj (P.obj A)) (P.obj A) :=
  P.ext (ScottHom.id (P.obj A))

/-- Functorial identity law `𝒫(id) = id`. -/
theorem DcpoKleisliTriple.map_id (P : DcpoKleisliTriple.{u}) (A : DcpoObj.{u}) :
    P.map (ScottHom.id A) = ScottHom.id (P.obj A) :=
  P.ext_eta A

/-- Functorial composition law `𝒫(g ∘ f) = 𝒫(g) ∘ 𝒫(f)`. -/
theorem DcpoKleisliTriple.map_comp (P : DcpoKleisliTriple.{u}) {A B C : DcpoObj.{u}}
    (g : ScottHom B C) (f : ScottHom A B) :
    P.map (g.comp f) = (P.map g).comp (P.map f) := by
  dsimp [DcpoKleisliTriple.map]
  rw [P.ext_comp]
  congr 1
  ext x
  exact congrArg (fun h : ScottHom B (P.obj C) ↦ h (f x)) (P.ext_comp_eta ((P.eta C).comp g)).symm

/-- Every `DcpoKleisliTriple` yields a `CategoryTheory.Monad DcpoObj.{u}` (`main.tex:343`). -/
def DcpoKleisliTriple.toMonad (P : DcpoKleisliTriple.{u}) : CategoryTheory.Monad DcpoObj.{u} where
  obj := P.obj
  map f := P.map f
  map_id := P.map_id
  map_comp f g := P.map_comp g f
  η := {
    app := P.eta
    naturality := fun _ _ f ↦ by
      change (P.eta _).comp f = (P.map f).comp (P.eta _)
      exact (P.ext_comp_eta ((P.eta _).comp f)).symm
  }
  μ := {
    app := P.mu
    naturality := fun A B f ↦ by
      change (P.mu B).comp (P.map (P.map f)) = (P.map f).comp (P.mu A)
      dsimp [DcpoKleisliTriple.mu, DcpoKleisliTriple.map]
      rw [P.ext_comp, P.ext_comp]
      congr 1
      ext x
      exact congrArg (fun h : ScottHom (P.obj B) (P.obj B) ↦ h (P.map f x))
        (P.ext_comp_eta (ScottHom.id (P.obj B)))
  }
  assoc A := by
    change (P.mu A).comp (P.map (P.mu A)) = (P.mu A).comp (P.mu (P.obj A))
    dsimp [DcpoKleisliTriple.mu, DcpoKleisliTriple.map]
    rw [P.ext_comp, P.ext_comp]
    congr 1
    ext x
    exact congrArg (fun h : ScottHom (P.obj A) (P.obj A) ↦ h (P.mu A x))
      (P.ext_comp_eta (ScottHom.id (P.obj A)))
  left_unit A := by
    change (P.mu A).comp (P.eta (P.obj A)) = ScottHom.id (P.obj A)
    exact P.ext_comp_eta (ScottHom.id (P.obj A))
  right_unit A := by
    change (P.mu A).comp (P.map (P.eta A)) = ScottHom.id (P.obj A)
    dsimp [DcpoKleisliTriple.mu, DcpoKleisliTriple.map]
    rw [P.ext_comp]
    have h : (P.ext (ScottHom.id (P.obj A))).comp ((P.eta (P.obj A)).comp (P.eta A)) =
        P.eta A := by
      ext x
      exact congrArg (fun h : ScottHom (P.obj A) (P.obj A) ↦ h (P.eta A x))
        (P.ext_comp_eta (ScottHom.id (P.obj A)))
    rw [h]
    exact P.ext_eta A

/-- Definition `StrgMonad` (`main.tex:345-357`, Moggi 1991): a tensorial strength
`t_{A, B} : A × 𝒫 B → 𝒫(A × B)` making a Kleisli triple on `DCPO` strong. -/
@[ext]
structure DcpoStrength (P : DcpoKleisliTriple.{u}) : Type (u + 1) where
  /-- Component `t_{A, B} : A × 𝒫 B → 𝒫(A × B)`. -/
  app : ∀ A B : DcpoObj.{u}, ScottHom (A.prod (P.obj B)) (P.obj (A.prod B))
  /-- Naturality of `t_{A, B}` in both arguments (`main.tex:349`). -/
  naturality : ∀ {A A' B B' : DcpoObj.{u}} (f : ScottHom A A') (g : ScottHom B B'),
    (app A' B').comp (f.prodMap (P.map g)) = (P.map (f.prodMap g)).comp (app A B)
  /-- Axiom (i): `𝒫(r_A) ∘ t_{1, A} = r_{𝒫 A}` (`main.tex:351`). -/
  unit_law : ∀ A : DcpoObj.{u},
    (P.map (ScottHom.leftUnitor A)).comp (app DcpoObj.unit A) = ScottHom.leftUnitor (P.obj A)
  /-- Axiom (ii): associativity law (`main.tex:352`). -/
  assoc_law : ∀ A B C : DcpoObj.{u},
    (P.map (ScottHom.assoc A B C)).comp (app (A.prod B) C) =
      ((app A (B.prod C)).comp ((ScottHom.id A).prodMap (app B C))).comp
        (ScottHom.assoc A B (P.obj C))
  /-- Axiom (iii): unit compatibility `t_{A, B} ∘ (id_A × η_B) = η_{A × B}` (`main.tex:353`). -/
  eta_law : ∀ A B : DcpoObj.{u},
    (app A B).comp ((ScottHom.id A).prodMap (P.eta B)) = P.eta (A.prod B)
  /-- Axiom (iv): multiplication compatibility (`main.tex:354`). -/
  mu_law : ∀ A B : DcpoObj.{u},
    (app A B).comp ((ScottHom.id A).prodMap (P.mu B)) =
      ((P.mu (A.prod B)).comp (P.map (app A B))).comp (app A (P.obj B))

/-- Repaired `Lemma EquaOfStrong` (uniqueness direction, `main.tex:361-369`): every strength on a
dcpo Kleisli triple is uniquely given by `t_{A, B}(a, u) = 𝒫(λ b. (a, b))(u)`. -/
theorem strength_eq_map_pair {P : DcpoKleisliTriple.{u}} (t : DcpoStrength P)
    (A B : DcpoObj.{u}) (a : A) (u : P.obj B) :
    t.app A B (a, u) = P.map (ScottHom.pairLeft a) u := by
  let pt : ScottHom DcpoObj.unit A := ⟨fun _ ↦ a, ScottContinuous.const a⟩
  let rInv : ScottHom B (DcpoObj.unit.prod B) :=
    ⟨fun b ↦ (PUnit.unit, b), (ScottContinuous.const PUnit.unit).prodMk ScottContinuous.id⟩
  have hnat := congrArg (fun h : ScottHom (DcpoObj.unit.prod (P.obj B)) (P.obj (A.prod B)) ↦
      h (PUnit.unit, u)) (t.naturality pt (ScottHom.id B))
  have hunit := congrArg (fun h : ScottHom (DcpoObj.unit.prod (P.obj B)) (P.obj B) ↦
      h (PUnit.unit, u)) (t.unit_law B)
  have hr_comp' : rInv.comp (ScottHom.leftUnitor B) = ScottHom.id (DcpoObj.unit.prod B) := by
    ext ⟨⟨⟩, b⟩; rfl
  have ht1 : t.app DcpoObj.unit B (PUnit.unit, u) = P.map rInv u := by
    have h1 := congrArg (P.map rInv) hunit
    change P.map rInv ((P.map (ScottHom.leftUnitor B)) (t.app DcpoObj.unit B (PUnit.unit, u))) =
      P.map rInv u at h1
    have hcomp : ((P.map rInv).comp (P.map (ScottHom.leftUnitor B))) =
        ScottHom.id (P.obj (DcpoObj.unit.prod B)) := by
      rw [← P.map_comp, hr_comp', P.map_id]
    have h2 := congrArg (fun h : ScottHom _ _ ↦ h (t.app DcpoObj.unit B (PUnit.unit, u))) hcomp
    exact h2.symm.trans h1
  have hpm : (pt.prodMap (ScottHom.id B)).comp rInv = ScottHom.pairLeft a := by
    ext b; rfl
  have hnat' : t.app A B (a, P.map (ScottHom.id B) u) =
      P.map (pt.prodMap (ScottHom.id B)) (t.app DcpoObj.unit B (PUnit.unit, u)) := hnat
  rw [P.map_id] at hnat'
  have hnat'' : t.app A B (a, u) =
      P.map (pt.prodMap (ScottHom.id B)) (t.app DcpoObj.unit B (PUnit.unit, u)) := hnat'
  rw [hnat'', ht1]
  have hcomp2 := congrArg (fun h : ScottHom (P.obj B) (P.obj (A.prod B)) ↦ h u)
    (P.map_comp (pt.prodMap (ScottHom.id B)) rInv)
  rw [hpm] at hcomp2
  exact hcomp2.symm

/-- Repaired `Lemma EquaOfStrong` (iff characterization, `main.tex:361-369`): a dcpo Kleisli
triple admits a strength iff `(a, u) ↦ 𝒫(λ b. (a, b))(u)` is Scott continuous for all dcpos
`A, B`. -/
theorem exists_strength_iff_map_pair_scottContinuous (P : DcpoKleisliTriple.{u}) :
    Nonempty (DcpoStrength P) ↔
      ∀ A B : DcpoObj.{u}, ScottContinuous (fun p : A × P.obj B ↦ P.map (ScottHom.pairLeft p.1) p.2)
    := by
  constructor
  · rintro ⟨t⟩ A B
    have heq : (fun p : A × P.obj B ↦ P.map (ScottHom.pairLeft p.1) p.2) = t.app A B := by
      funext ⟨a, u⟩
      exact (strength_eq_map_pair t A B a u).symm
    rw [heq]
    exact (t.app A B).scottContinuous
  · intro hsc
    refine ⟨{
      app := fun A B ↦ ⟨fun p ↦ P.map (ScottHom.pairLeft p.1) p.2, hsc A B⟩
      naturality := fun f g ↦ by
        ext ⟨a, u⟩
        change P.map (ScottHom.pairLeft (f a)) (P.map g u) =
          P.map (f.prodMap g) (P.map (ScottHom.pairLeft a) u)
        have h1 : (ScottHom.pairLeft (f a)).comp g =
            (f.prodMap g).comp (ScottHom.pairLeft a) := rfl
        have h2 : P.map ((ScottHom.pairLeft (f a)).comp g) =
            (P.map (f.prodMap g)).comp (P.map (ScottHom.pairLeft a)) := by
          rw [h1]
          exact P.map_comp (f.prodMap g) (ScottHom.pairLeft a)
        exact congrArg (fun h : ScottHom _ _ ↦ h u)
          ((P.map_comp (ScottHom.pairLeft (f a)) g).symm.trans h2)
      unit_law := fun A ↦ by
        ext ⟨⟨⟩, u⟩
        change P.map (ScottHom.leftUnitor A) (P.map (ScottHom.pairLeft PUnit.unit) u) = u
        have h1 : (ScottHom.leftUnitor A).comp (ScottHom.pairLeft PUnit.unit) =
            ScottHom.id A := rfl
        have h2 : P.map ((ScottHom.leftUnitor A).comp (ScottHom.pairLeft PUnit.unit)) =
            ScottHom.id (P.obj A) := by
          rw [h1, P.map_id]
        exact congrArg (fun h : ScottHom _ _ ↦ h u)
          ((P.map_comp (ScottHom.leftUnitor A) (ScottHom.pairLeft PUnit.unit)).symm.trans h2)
      assoc_law := fun A B C ↦ by
        ext ⟨⟨a, b⟩, u⟩
        change P.map (ScottHom.assoc A B C) (P.map (ScottHom.pairLeft (a, b)) u) =
          P.map (ScottHom.pairLeft a) (P.map (ScottHom.pairLeft b) u)
        have h1 : (ScottHom.assoc A B C).comp (ScottHom.pairLeft (a, b)) =
            (ScottHom.pairLeft a).comp (ScottHom.pairLeft b) := rfl
        have h2 : P.map ((ScottHom.assoc A B C).comp (ScottHom.pairLeft (a, b))) =
            (P.map (ScottHom.pairLeft a)).comp (P.map (ScottHom.pairLeft b)) := by
          rw [h1]
          exact P.map_comp (ScottHom.pairLeft a) (ScottHom.pairLeft b)
        exact congrArg (fun h : ScottHom _ _ ↦ h u)
          ((P.map_comp (ScottHom.assoc A B C) (ScottHom.pairLeft (a, b))).symm.trans h2)
      eta_law := fun A B ↦ by
        ext ⟨a, b⟩
        change P.map (ScottHom.pairLeft a) (P.eta B b) = P.eta (A.prod B) (a, b)
        exact congrArg (fun h : ScottHom _ _ ↦ h b)
          (P.ext_comp_eta ((P.eta (A.prod B)).comp (ScottHom.pairLeft a)))
      mu_law := fun A B ↦ by
        ext ⟨a, U⟩
        let tAB : ScottHom (A.prod (P.obj B)) (P.obj (A.prod B)) :=
          ⟨fun p ↦ P.map (ScottHom.pairLeft p.1) p.2, hsc A B⟩
        change P.map (ScottHom.pairLeft a) (P.mu B U) =
          P.mu (A.prod B) (P.map tAB (P.map (ScottHom.pairLeft a) U))
        have hleft : (P.map (ScottHom.pairLeft a)).comp (P.mu B) =
            P.ext (P.map (ScottHom.pairLeft a)) := by
          dsimp [DcpoKleisliTriple.mu, DcpoKleisliTriple.map]
          rw [P.ext_comp]; rfl
        have hright : (P.mu (A.prod B)).comp ((P.map tAB).comp (P.map (ScottHom.pairLeft a))) =
            P.ext (P.map (ScottHom.pairLeft a)) := by
          rw [← P.map_comp]
          have hsub : tAB.comp (ScottHom.pairLeft a) = P.map (ScottHom.pairLeft a) := rfl
          rw [hsub]
          dsimp [DcpoKleisliTriple.mu, DcpoKleisliTriple.map]
          rw [P.ext_comp]
          congr 1
          ext v
          exact congrArg (fun h : ScottHom _ _ ↦ h (P.map (ScottHom.pairLeft a) v))
            (P.ext_comp_eta (ScottHom.id (P.obj (A.prod B))))
        exact congrArg (fun h : ScottHom _ _ ↦ h U) (hleft.trans hright.symm)
    }⟩

/-- Disjoint union `X ⊔ Disc(X)` carrying the original order on `inl` and discrete order on `inr`:
used to construct a dcpo monad that is not strong (`Lemma EquaOfStrong` counterexample). -/
inductive DiscCopy (α : Type u) : Type u where
  /-- Left copy carrying the original order on `α`. -/
  | inl : α → DiscCopy α
  /-- Right copy carrying the discrete order on `α`. -/
  | inr : α → DiscCopy α

instance instPartialOrderDiscCopy {α : Type u} [PartialOrder α] : PartialOrder (DiscCopy α) where
  le a b := match a, b with
    | .inl x, .inl y => x ≤ y
    | .inr x, .inr y => x = y
    | _, _ => False
  le_refl a := by cases a with | inl _ => exact le_rfl | inr _ => rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      first | exact False.elim hab | exact False.elim hbc | exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;>
      first
      | exact False.elim hab
      | exact congrArg DiscCopy.inl (le_antisymm hab hba)
      | exact congrArg DiscCopy.inr hab

instance instIsDcpoDiscCopy {α : Type u} [PartialOrder α] [IsDcpo α] : IsDcpo (DiscCopy α) where
  directed_has_lub d hne hdir := by
    obtain ⟨x₀, hx₀⟩ := hne
    cases x₀ with
    | inl a₀ =>
      have hinl : ∀ z ∈ d, ∃ a, z = DiscCopy.inl a := by
        intro z hz
        obtain ⟨w, _, h₁, h₂⟩ := hdir _ hx₀ _ hz
        cases w with
        | inl b =>
          cases z with
          | inl c => exact ⟨c, rfl⟩
          | inr _ => exact False.elim h₂
        | inr _ => exact False.elim h₁
      let dL : Set α := { a | DiscCopy.inl a ∈ d }
      have hdLne : dL.Nonempty := ⟨a₀, hx₀⟩
      have hdLdir : DirectedOn (· ≤ ·) dL := by
        intro a ha b hb
        obtain ⟨w, hw, haw, hbw⟩ := hdir _ ha _ hb
        obtain ⟨c, rfl⟩ := hinl w hw
        exact ⟨c, hw, haw, hbw⟩
      obtain ⟨s, hs⟩ := IsDcpo.directed_has_lub hdLne hdLdir
      refine ⟨DiscCopy.inl s, ?_, ?_⟩
      · intro z hz
        obtain ⟨a, rfl⟩ := hinl z hz
        exact hs.1 hz
      · intro u hu
        cases u with
        | inl b => exact hs.2 fun a ha ↦ hu ha
        | inr _ => exact False.elim (hu hx₀)
    | inr a₀ =>
      have hsing : ∀ z ∈ d, z = DiscCopy.inr a₀ := by
        intro z hz
        obtain ⟨w, _, h₁, h₂⟩ := hdir _ hx₀ _ hz
        cases w with
        | inl _ => exact False.elim h₁
        | inr b =>
          have hba : a₀ = b := h₁
          cases z with
          | inl _ => exact False.elim h₂
          | inr c =>
            have hcb : c = b := h₂
            exact congrArg DiscCopy.inr (hcb.trans hba.symm)
      refine ⟨DiscCopy.inr a₀, fun z hz ↦ by rw [hsing z hz], fun u hu ↦ hu hx₀⟩

/-- The Kleisli triple `𝒫(X) = X ⊔ Disc(X)` on `DCPO`. -/
def discCopyKleisliTriple : DcpoKleisliTriple.{u} where
  obj A := DcpoObj.of (DiscCopy A)
  eta A := ⟨DiscCopy.inl, fun d hne _ _ hlub ↦
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact hlub.1 hx,
     fun u hu ↦ by
       cases u with
       | inl b => exact hlub.2 fun x hx ↦ hu ⟨x, hx, rfl⟩
       | inr _ => exact False.elim (hu ⟨hne.some, hne.some_mem, rfl⟩)⟩⟩
  ext {A B} f :=
    let fn : DiscCopy A → DiscCopy B := fun z ↦
      match z with
      | .inl a => f a
      | .inr a => match f a with | .inl b => .inr b | .inr b => .inr b
    ⟨fn, fun d hne hdir s hs ↦ by
      cases s with
      | inl a =>
        have hinl : ∀ z ∈ d, ∃ x, z = DiscCopy.inl x := fun z hz ↦ by
          have hza := hs.1 hz
          cases z with
          | inl x => exact ⟨x, rfl⟩
          | inr _ => exact False.elim hza
        let dL : Set A := { x | DiscCopy.inl x ∈ d }
        have hdLne : dL.Nonempty := by
          obtain ⟨z, hz⟩ := hne; obtain ⟨x, rfl⟩ := hinl z hz; exact ⟨x, hz⟩
        have hdLdir : DirectedOn (· ≤ ·) dL := by
          intro x hx y hy
          obtain ⟨w, hw, hxw, hyw⟩ := hdir _ hx _ hy
          obtain ⟨c, rfl⟩ := hinl w hw
          exact ⟨c, hw, hxw, hyw⟩
        have hdLlub : IsLUB dL a :=
          ⟨fun x hx ↦ hs.1 hx, fun b hb ↦
            show DiscCopy.inl a ≤ DiscCopy.inl b from hs.2 fun z hz ↦ by
              obtain ⟨x, rfl⟩ := hinl z hz
              exact hb hz⟩
        have hflub := f.scottContinuous hdLne hdLdir hdLlub
        refine ⟨by
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨x, rfl⟩ := hinl z hz
          exact hflub.1 ⟨x, hz, rfl⟩,
          fun u hu ↦ hflub.2 (by rintro _ ⟨x, hx, rfl⟩; exact hu ⟨DiscCopy.inl x, hx, rfl⟩)⟩
      | inr a =>
        have hsing : ∀ z ∈ d, z = DiscCopy.inr a := fun z hz ↦ by
          have hza := hs.1 hz
          cases z with
          | inl _ => exact False.elim hza
          | inr x => exact congrArg DiscCopy.inr hza
        refine ⟨by rintro _ ⟨z, hz, rfl⟩; rw [hsing z hz]; exact le_rfl,
          fun u hu ↦ by
            obtain ⟨z, hz⟩ := hne
            have hza := hsing z hz
            rw [← hza]
            exact hu ⟨z, hz, rfl⟩⟩⟩
  ext_eta A := by
    ext z; cases z <;> rfl
  ext_comp_eta f := by
    ext x; rfl
  ext_comp f g := by
    ext z
    cases z with
    | inl a => rfl
    | inr a =>
      simp only [ScottHom.comp]
      change (match (match g a with | .inl b => DiscCopy.inr b | .inr b => DiscCopy.inr b) with
        | .inl b => f b
        | .inr b => match f b with | .inl c => DiscCopy.inr c | .inr c => DiscCopy.inr c) =
        match (match g a with
          | .inl b => f b
          | .inr b => match f b with | .inl c => DiscCopy.inr c | .inr c => DiscCopy.inr c) with
        | .inl c => DiscCopy.inr c | .inr c => DiscCopy.inr c
      cases g a with
      | inl b => rfl
      | inr b => dsimp only; cases f b <;> rfl

/-- Formalization Note (`main.tex:361-369`): counterexample disproving the unrestricted statement
of `Lemma EquaOfStrong` — the dcpo monad `discCopyKleisliTriple` admits no tensorial strength. -/
theorem not_all_dcpo_monads_strong :
    ∃ P : DcpoKleisliTriple.{0}, ¬ Nonempty (DcpoStrength P) := by
  refine ⟨discCopyKleisliTriple.{0}, fun hst ↦ ?_⟩
  have hsc := (exists_strength_iff_map_pair_scottContinuous discCopyKleisliTriple.{0}).mp hst
  let A : DcpoObj.{0} := DcpoObj.of unitInterval
  let B : DcpoObj.{0} := DcpoObj.unit
  have hmono : Monotone (fun p : A × discCopyKleisliTriple.obj B ↦
      discCopyKleisliTriple.map (ScottHom.pairLeft p.1) p.2) := (hsc A B).monotone
  have hle : (((0 : unitInterval), DiscCopy.inr PUnit.unit) : A × DiscCopy PUnit) ≤
      ((1 : unitInterval), DiscCopy.inr PUnit.unit) := ⟨unitInterval.nonneg _, rfl⟩
  have hres := hmono hle
  change (((0 : unitInterval), PUnit.unit) : unitInterval × PUnit) =
      ((1 : unitInterval), PUnit.unit) at hres
  exact zero_ne_one (congrArg Prod.fst hres)

end DcpoCategoryAndMonads

section ModifyMonad

/-- Definition (`main.tex:372-380`): a Kleisli triple `(𝒫, η, †)` on `DCPO` arrives at
`DCPO 𝕋` via `R` when each `𝒫 A` carries a `DcpoAlgebra T` structure such that every `f†`
is a `DcpoAlgebraHom`. -/
structure ArrivesAtTotal (T : DTheory.{w}) (P : DcpoKleisliTriple.{u}) : Type (max w (u + 1)) where
  /-- Algebra structure `R(𝒫 A)` on each `𝒫 A`. -/
  alg : ∀ A : DcpoObj.{u}, DcpoAlgebra T (P.obj A)
  /-- Every Kleisli extension `f†` preserves `Σ₀` operations. -/
  ext_map_op0 : ∀ {A B : DcpoObj.{u}} (f : ScottHom A (P.obj B))
    (op : T.Op0) (x : Fin (T.arity0 op) → P.obj A),
    P.ext f ((alg A).op0 op x) = (alg B).op0 op (P.ext f ∘ x)
  /-- Every Kleisli extension `f†` preserves `Σ₁` operations. -/
  ext_map_op1 : ∀ {A B : DcpoObj.{u}} (f : ScottHom A (P.obj B))
    (op : T.Op1) (x : Op1Input T.toDSignature (P.obj A) op),
    P.ext f ((alg A).op1 op x) = (alg B).op1 op (x.map (P.ext f))

/-- Homomorphism view of `P.ext f` in `DCPO(𝕋, Ω)` when `P` arrives at `DCPO 𝕋`. -/
def ArrivesAtTotal.extObdaHom {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature)
    {A B : DcpoObj.{u}} (f : ScottHom A (P.obj B)) :
    ObdaHom ((R.alg A).toObda Ω) ((R.alg B).toObda Ω) where
  toFun := P.ext f
  scottContinuous := (P.ext f).scottContinuous
  map_op0 op x _ := R.ext_map_op0 f op x
  map_op1 op x := R.ext_map_op1 f op x

/-- Definition (`main.tex:372-380`): a Kleisli triple `(𝒫, η, †)` on `DCPO` arrives at
`DCPO(𝕋, Ω)` via `R*` when each `𝒫 A` carries an `Obda T Ω` structure such that every `f†`
is an `ObdaHom`. -/
structure ArrivesAtObda (T : DTheory.{w}) (Ω : OrderBoundSystem.{w, u} T.toDSignature)
    (P : DcpoKleisliTriple.{u}) : Type (max w (u + 1)) where
  /-- Order-bound algebra structure `R*(𝒫 A)` on each `𝒫 A`. -/
  alg : ∀ A : DcpoObj.{u}, Obda T Ω (P.obj A)
  /-- Every Kleisli extension `f†` preserves defined `Σ₀` operations. -/
  ext_map_op0 : ∀ {A B : DcpoObj.{u}} (f : ScottHom A (P.obj B))
    (op : T.Op0) (x : Fin (T.arity0 op) → P.obj A) (hx : x ∈ (Ω.bound op).pred (P.obj A)),
    P.ext f ((alg A).op0 op x hx) =
      (alg B).op0 op (P.ext f ∘ x) ((Ω.bound op).map_mem (P.ext f).scottContinuous.monotone hx)
  /-- Every Kleisli extension `f†` preserves `Σ₁` operations. -/
  ext_map_op1 : ∀ {A B : DcpoObj.{u}} (f : ScottHom A (P.obj B))
    (op : T.Op1) (x : Op1Input T.toDSignature (P.obj A) op),
    P.ext f ((alg A).op1 op x) = (alg B).op1 op (x.map (P.ext f))

/-- Carrier set `𝒫* L = cl^{(𝕋, Ω)}_{R(𝒫 L)}(η_L(L))` (`main.tex:385`). -/
@[expose] def modifiedCarrier {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature) (L : DcpoObj.{u}) :
    Set (P.obj L) :=
  subObdaClosure ((R.alg L).toObda Ω) (range (P.eta L))

/-- `𝒫* L` as a `DcpoObj`. -/
@[expose] def modifiedObj {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature) (L : DcpoObj.{u}) :
    DcpoObj.{u} :=
  @DcpoObj.of (modifiedCarrier R Ω L) inferInstance
    (isDcpo_subtype_of_dirSupClosed (isSubObda_subObdaClosure ((R.alg L).toObda Ω) _).dirSupClosed)

/-- Inclusion `inc*_L : 𝒫* L → 𝒫 L` (`main.tex:387`). -/
@[expose] def modifiedInc {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature) (L : DcpoObj.{u}) :
    ScottHom (modifiedObj R Ω L) (P.obj L) where
  toFun := Subtype.val
  scottContinuous :=
    scottContinuous_subtype_val_of_dirSupClosed
      (isSubObda_subObdaClosure ((R.alg L).toObda Ω) (range (P.eta L))).dirSupClosed

/-- Theorem (`main.tex:382-411`, part 1): `(𝒫*, η*, †*)` is a well-defined Kleisli triple on
`DCPO`. -/
@[expose] def modifiedKleisliTriple {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature) :
    DcpoKleisliTriple.{u} where
  obj := modifiedObj R Ω
  eta L := {
    toFun := fun x ↦ ⟨P.eta L x, subset_subObdaClosure _ _ (mem_range_self x)⟩
    scottContinuous :=
      scottContinuous_codRestrict_of_dirSupClosed
        (P.eta L).scottContinuous
        (fun x ↦ subset_subObdaClosure _ _ (mem_range_self x))
  }
  ext {L M} f :=
    let fFull : ScottHom L (P.obj M) := (modifiedInc R Ω M).comp f
    have hmaps : ∀ x : modifiedObj R Ω L, P.ext fFull x.1 ∈ modifiedCarrier R Ω M := by
      intro x
      have h1 := (R.extObdaHom Ω fFull).mapsTo_subObdaClosure (range (P.eta L)) x.2
      have himg : (P.ext fFull) '' range (P.eta L) ⊆ modifiedCarrier R Ω M := by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        have hcomp := congrArg (fun h : ScottHom L (P.obj M) ↦ h a) (P.ext_comp_eta fFull)
        change P.ext fFull (P.eta L a) = (f a).1 at hcomp
        rw [hcomp]
        exact (f a).2
      exact subObdaClosure_minimal ((R.alg M).toObda Ω) himg
        (isSubObda_subObdaClosure ((R.alg M).toObda Ω) (range (P.eta M))) h1
    { toFun := fun x ↦ ⟨P.ext fFull x.1, hmaps x⟩
      scottContinuous :=
        scottContinuous_codRestrict_of_dirSupClosed
          ((modifiedInc R Ω L).scottContinuous.comp (P.ext fFull).scottContinuous)
          hmaps }
  ext_eta L := by
    ext x
    apply Subtype.ext
    change P.ext (P.eta L) x.1 = x.1
    exact congrArg (fun h : ScottHom (P.obj L) (P.obj L) ↦ h x.1) (P.ext_eta L)
  ext_comp_eta {L M} f := by
    ext x
    apply Subtype.ext
    change P.ext ((modifiedInc R Ω M).comp f) (P.eta L x) = (f x).1
    exact congrArg (fun h : ScottHom L (P.obj M) ↦ h x)
      (P.ext_comp_eta ((modifiedInc R Ω M).comp f))
  ext_comp {L M N} g f := by
    ext x
    apply Subtype.ext
    exact congrArg (fun h : ScottHom (P.obj L) (P.obj N) ↦ h x.1)
      (P.ext_comp ((modifiedInc R Ω N).comp g) ((modifiedInc R Ω M).comp f))

/-- Theorem (`main.tex:382-411`, part 2): the modified Kleisli triple `(𝒫*, η*, †*)` arrives at
`DCPO(𝕋, Ω)` via the induced sub o.b.d.algebra structure `R*`. -/
def modifiedKleisliTriple_arrivesAt {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature) :
    ArrivesAtObda T Ω (modifiedKleisliTriple R Ω) where
  alg L :=
    subObda ((R.alg L).toObda Ω)
      (isSubObda_subObdaClosure ((R.alg L).toObda Ω) (range (P.eta L)))
  ext_map_op0 f op x _ :=
    Subtype.ext (R.ext_map_op0 ((modifiedInc R Ω _).comp f) op (Subtype.val ∘ x))
  ext_map_op1 f op x :=
    Subtype.ext (R.ext_map_op1 ((modifiedInc R Ω _).comp f) op (x.map Subtype.val))

/-- Theorem (`main.tex:391, 413-427`, part 3): if `(𝒫, η, †)` is strong with strength `t`, then
`(𝒫*, η*, †*)` is strong and its strength `t*_{A, B}` is the restriction and co-restriction of
`t_{A, B}`. -/
def modifiedKleisliTriple_strong {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature)
    (t : DcpoStrength P) :
    DcpoStrength (modifiedKleisliTriple R Ω) :=
  have hmaps : ∀ (A B : DcpoObj.{u}) (a : A) (u : modifiedObj R Ω B),
      t.app A B (a, u.1) ∈ modifiedCarrier R Ω (A.prod B) := by
    intro A B a u
    rw [strength_eq_map_pair t A B a u.1]
    have h1 :=
      (R.extObdaHom Ω ((P.eta (A.prod B)).comp (ScottHom.pairLeft a))).mapsTo_subObdaClosure
        (range (P.eta B)) u.2
    have himg : (P.map (ScottHom.pairLeft a)) '' range (P.eta B) ⊆
        modifiedCarrier R Ω (A.prod B) := by
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      have heta := congrArg (fun h : ScottHom B (P.obj (A.prod B)) ↦ h b)
        (P.ext_comp_eta ((P.eta (A.prod B)).comp (ScottHom.pairLeft a)))
      change P.map (ScottHom.pairLeft a) (P.eta B b) = P.eta (A.prod B) (a, b) at heta
      rw [heta]
      exact subset_subObdaClosure _ _ (mem_range_self (a, b))
    exact subObdaClosure_minimal ((R.alg (A.prod B)).toObda Ω) himg
      (isSubObda_subObdaClosure ((R.alg (A.prod B)).toObda Ω) (range (P.eta (A.prod B)))) h1
  have hsc : ∀ A B : DcpoObj.{u},
      ScottContinuous (fun p : A × modifiedObj R Ω B ↦
        (⟨t.app A B (p.1, p.2.1), hmaps A B p.1 p.2⟩ : modifiedObj R Ω (A.prod B))) := by
    intro A B
    exact scottContinuous_codRestrict_of_dirSupClosed
      (((ScottHom.id A).prodMap (modifiedInc R Ω B)).scottContinuous.comp
        (t.app A B).scottContinuous)
      (fun p ↦ hmaps A B p.1 p.2)
  { app := fun A B ↦ ⟨fun p ↦ ⟨t.app A B (p.1, p.2.1), hmaps A B p.1 p.2⟩, hsc A B⟩
    naturality := fun {A A' B B'} f g ↦ by
      ext ⟨a, u⟩
      apply Subtype.ext
      exact congrArg (fun h : ScottHom _ _ ↦ h (a, u.1)) (t.naturality f g)
    unit_law := fun A ↦ by
      ext ⟨⟨⟩, u⟩
      apply Subtype.ext
      exact congrArg (fun h : ScottHom _ _ ↦ h (PUnit.unit, u.1)) (t.unit_law A)
    assoc_law := fun A B C ↦ by
      ext ⟨⟨a, b⟩, u⟩
      apply Subtype.ext
      exact congrArg (fun h : ScottHom _ _ ↦ h ((a, b), u.1)) (t.assoc_law A B C)
    eta_law := fun A B ↦ by
      ext ⟨a, b⟩
      apply Subtype.ext
      exact congrArg (fun h : ScottHom _ _ ↦ h (a, b)) (t.eta_law A B)
    mu_law := fun A B ↦ by
      ext ⟨a, U⟩
      apply Subtype.ext
      let tStarAB : ScottHom (A.prod (modifiedObj R Ω B)) (modifiedObj R Ω (A.prod B)) :=
        ⟨fun p ↦ ⟨t.app A B (p.1, p.2.1), hmaps A B p.1 p.2⟩, hsc A B⟩
      have hmap_eq : (modifiedInc R Ω (A.prod B)).comp tStarAB =
          (t.app A B).comp ((ScottHom.id A).prodMap (modifiedInc R Ω B)) := rfl
      have hmu_map : (P.mu (A.prod B)).comp (P.map ((modifiedInc R Ω (A.prod B)).comp tStarAB)) =
          P.ext ((modifiedInc R Ω (A.prod B)).comp tStarAB) := by
        dsimp [DcpoKleisliTriple.mu, DcpoKleisliTriple.map]
        rw [P.ext_comp]
        congr 1; ext v
        exact congrArg (fun h : ScottHom _ _ ↦ h (((modifiedInc R Ω (A.prod B)).comp tStarAB) v))
          (P.ext_comp_eta (ScottHom.id _))
      have hrhs : ((modifiedKleisliTriple R Ω).mu (A.prod B)
          ((modifiedKleisliTriple R Ω).map tStarAB
            ⟨t.app A (modifiedObj R Ω B) (a, U.1), hmaps A (modifiedObj R Ω B) a U⟩)).1 =
          P.ext ((modifiedInc R Ω (A.prod B)).comp tStarAB)
            (t.app A (modifiedObj R Ω B) (a, U.1)) := by
        have heq1 : ((modifiedKleisliTriple R Ω).mu (A.prod B)
            ((modifiedKleisliTriple R Ω).map tStarAB
              ⟨t.app A (modifiedObj R Ω B) (a, U.1), hmaps A (modifiedObj R Ω B) a U⟩)).1 =
            P.ext (modifiedInc R Ω (A.prod B))
              (P.ext ((P.eta (modifiedObj R Ω (A.prod B))).comp tStarAB)
                (t.app A (modifiedObj R Ω B) (a, U.1))) := rfl
        rw [heq1]
        have hcomp : P.ext (modifiedInc R Ω (A.prod B))
            (P.ext ((P.eta (modifiedObj R Ω (A.prod B))).comp tStarAB)
              (t.app A (modifiedObj R Ω B) (a, U.1))) =
            P.ext ((P.ext (modifiedInc R Ω (A.prod B))).comp
              ((P.eta (modifiedObj R Ω (A.prod B))).comp tStarAB))
              (t.app A (modifiedObj R Ω B) (a, U.1)) :=
          congrArg (fun h : ScottHom _ _ ↦ h (t.app A (modifiedObj R Ω B) (a, U.1)))
            (P.ext_comp (modifiedInc R Ω (A.prod B))
              ((P.eta (modifiedObj R Ω (A.prod B))).comp tStarAB))
        rw [hcomp]
        have hinner : (P.ext (modifiedInc R Ω (A.prod B))).comp
            ((P.eta (modifiedObj R Ω (A.prod B))).comp tStarAB) =
            (modifiedInc R Ω (A.prod B)).comp tStarAB := by
          ext p
          exact congrArg (fun h : ScottHom _ _ ↦ h (tStarAB p))
            (P.ext_comp_eta (modifiedInc R Ω (A.prod B)))
        rw [hinner]
      have hnat : t.app A (P.obj B) (a, P.map (modifiedInc R Ω B) U.1) =
          P.map ((ScottHom.id A).prodMap (modifiedInc R Ω B))
            (t.app A (modifiedObj R Ω B) (a, U.1)) :=
        congrArg (fun h : ScottHom _ _ ↦ h (a, U.1))
          (t.naturality (ScottHom.id A) (modifiedInc R Ω B))
      have hcomp_mu : (P.mu B).comp (P.map (modifiedInc R Ω B)) = P.ext (modifiedInc R Ω B) := by
        dsimp [DcpoKleisliTriple.mu, DcpoKleisliTriple.map]
        rw [P.ext_comp]
        congr 1; ext v
        exact congrArg (fun h : ScottHom _ _ ↦ h (modifiedInc R Ω B v))
          (P.ext_comp_eta (ScottHom.id _))
      have h1' : t.app A B (a, P.mu B (P.map (modifiedInc R Ω B) U.1)) =
          P.mu (A.prod B) (P.map (t.app A B)
            (t.app A (P.obj B) (a, P.map (modifiedInc R Ω B) U.1))) :=
        congrArg (fun h : ScottHom _ _ ↦ h (a, P.map (modifiedInc R Ω B) U.1)) (t.mu_law A B)
      have hfinal : ((modifiedKleisliTriple R Ω).mu (A.prod B)
          ((modifiedKleisliTriple R Ω).map tStarAB
            ⟨t.app A (modifiedObj R Ω B) (a, U.1), hmaps A (modifiedObj R Ω B) a U⟩)).1 =
          t.app A B (a, P.ext (modifiedInc R Ω B) U.1) := by
        rw [hrhs, ← hmu_map, hmap_eq, P.map_comp]
        have hstep : P.mu (A.prod B) (P.map (t.app A B)
            (P.map ((ScottHom.id A).prodMap (modifiedInc R Ω B))
              (t.app A (modifiedObj R Ω B) (a, U.1)))) =
            t.app A B (a, P.ext (modifiedInc R Ω B) U.1) := by
          rw [← hnat, ← h1']
          exact congrArg (fun v ↦ t.app A B (a, v))
            (congrArg (fun h : ScottHom _ _ ↦ h U.1) hcomp_mu)
        exact hstep
      exact hfinal.symm }

/-- Verification that the restricted strength `t*_{A, B}` agrees pointwise with `t_{A, B}`
(`main.tex:391`). -/
theorem modifiedKleisliTriple_strong_val {T : DTheory.{w}} {P : DcpoKleisliTriple.{u}}
    (R : ArrivesAtTotal T P) (Ω : OrderBoundSystem.{w, u} T.toDSignature)
    (t : DcpoStrength P) (A B : DcpoObj.{u}) (a : A) (u : modifiedObj R Ω B) :
    ((modifiedKleisliTriple_strong R Ω t).app A B (a, u)).1 = t.app A B (a, u.1) := by
  rfl

end ModifyMonad

end Papers.arxiv_2503_06036
