module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.CoreSemantics

/-!
# Nominal Equivariance and Spine-Cut Freshening for Core CLASS

This module establishes channel-bijection equivariance of CLASS processes, evaluation contexts,
linear/shared extraction relations, and operational transitions (`step_perm`), together with
alpha-freshening of spine-cut channels (`ExtractLinear.freshen_aux`, `ExtractShare.freshen_aux`)
used in the deadlock-freedom proof.

## Main results

- `Papers.arxiv_2505_20848.Process.perm_comp`: Channel permutations compose as a group action.
- `Papers.arxiv_2505_20848.Process.perm_one`: Identity channel permutation is the identity.
- `Papers.arxiv_2505_20848.Process.mem_freeChans_perm`: Equivariance of `Process.freeChans`.
- `Papers.arxiv_2505_20848.step_perm`: Operational semantics `Step` is equivariant under
  channel bijections `Equiv.Perm Chan`.
- `Papers.arxiv_2505_20848.ExtractLinear.freshen_aux`: Spine-cut freshening for linear
  extraction.
- `Papers.arxiv_2505_20848.ExtractShare.freshen_aux`: Spine-cut freshening for shared
  extraction.
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib

/-! ### Nominal Equivariance of Contexts, Extraction, and Transitions -/

private theorem perm_swap_conj (σ : Equiv.Perm Chan) (y w : Chan) :
    σ * Equiv.swap y w = Equiv.swap (σ y) (σ w) * σ := by
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases h1 : z = y
  · subst h1; simp
  · by_cases h2 : z = w
    · subst h2
      have hne : σ z ≠ σ y := fun h ↦ h1 (σ.injective h)
      simp [h1, hne]
    · have h1' : σ z ≠ σ y := fun h ↦ h1 (σ.injective h)
      have h2' : σ z ≠ σ w := fun h ↦ h2 (σ.injective h)
      simp [h1, h2, h1', h2']

/-- Composing two channel permutations on a process equals applying their product. -/
theorem Process.perm_comp (σ τ : Equiv.Perm Chan) (p : Process) :
    (p.perm τ).perm σ = p.perm (σ * τ) := by
  induction p using Process.rec
      (motive_2 := fun bs ↦
        Process.perm.permBranches σ (Process.perm.permBranches τ bs) =
          Process.perm.permBranches (σ * τ) bs)
      (motive_3 := fun pr ↦ (pr.2.perm τ).perm σ = pr.2.perm (σ * τ)) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    simp [Equiv.Perm.mul_apply]
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [Equiv.Perm.mul_apply, ihp, ihq]
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [Equiv.Perm.mul_apply, ih]
  | affine _ env _ ih =>
    simp [Equiv.Perm.mul_apply, ih, List.map_map, Function.comp_def]
  | offer _ _ ihbs =>
    simp [Equiv.Perm.mul_apply, ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.perm.permBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- Applying the identity permutation leaves a process unchanged. -/
@[simp]
theorem Process.perm_one (p : Process) : p.perm 1 = p := by
  induction p using Process.rec
      (motive_2 := fun bs ↦ Process.perm.permBranches 1 bs = bs)
      (motive_3 := fun pr ↦ pr.2.perm 1 = pr.2) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    simp
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [ihp, ihq]
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [ih]
  | affine _ env _ ih =>
    simp [ih]
  | offer _ _ ihbs =>
    simp [ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.perm.permBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

private theorem Process.perm_substInt (σ : Equiv.Perm Chan) (v : VVar) (n : ℤ) (p : Process) :
    (p.substInt v n).perm σ = (p.perm σ).substInt v n := by
  induction p using Process.rec
      (motive_2 := fun bs ↦
        Process.perm.permBranches σ (Process.substInt.substIntBranches v n bs) =
          Process.substInt.substIntBranches v n (Process.perm.permBranches σ bs))
      (motive_3 := fun pr ↦ (pr.2.substInt v n).perm σ = (pr.2.perm σ).substInt v n) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    simp
  | letInt _ w _ ih =>
    by_cases h : w = v <;> simp [h, ih]
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [ihp, ihq]
  | println _ _ ih | wait _ _ ih | letStr _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [ih]
  | offer _ _ ihbs =>
    simp [ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.perm.permBranches, Process.substInt.substIntBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

private theorem Process.perm_substStr (σ : Equiv.Perm Chan) (v : VVar) (s : String) (p : Process) :
    (p.substStr v s).perm σ = (p.perm σ).substStr v s := by
  induction p using Process.rec
      (motive_2 := fun bs ↦
        Process.perm.permBranches σ (Process.substStr.substStrBranches v s bs) =
          Process.substStr.substStrBranches v s (Process.perm.permBranches σ bs))
      (motive_3 := fun pr ↦ (pr.2.substStr v s).perm σ = (pr.2.perm σ).substStr v s) with
  | zero | fwd _ _ | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    simp
  | letStr _ w _ ih =>
    by_cases h : w = v <;> simp [h, ih]
  | par _ _ ihp ihq | cut _ _ _ _ ihp ihq | send _ _ _ _ ihp ihq | put _ _ _ _ ihp ihq
  | share _ _ _ _ ihp ihq | shareExp _ _ _ ihp ihq =>
    simp [ihp, ihq]
  | println _ _ ih | wait _ _ ih | letInt _ _ _ ih | recv _ _ _ ih
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih | cell _ _ _ ih | take _ _ _ ih
  | bang _ _ _ ih | call _ _ _ ih | weaken _ _ ih =>
    simp [ih]
  | offer _ _ ihbs =>
    simp [ihbs]
  | nil => rfl
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.perm.permBranches, Process.substStr.substStrBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- Free channels of a permuted process `p.perm σ`. -/
theorem Process.mem_freeChans_perm (σ : Equiv.Perm Chan) (p : Process) (c : Chan) :
    c ∈ (p.perm σ).freeChans ↔ σ.symm c ∈ p.freeChans := by
  induction p using Process.rec
      (motive_2 := fun bs ↦
        c ∈ Process.freeChans.freeChansBranches (Process.perm.permBranches σ bs) ↔
          σ.symm c ∈ Process.freeChans.freeChansBranches bs)
      (motive_3 := fun pr ↦ c ∈ (pr.2.perm σ).freeChans ↔ σ.symm c ∈ pr.2.freeChans) with
  | zero => simp
  | fwd _ _ =>
    simp [Equiv.symm_apply_eq]
  | close _ | valInt _ _ | valStr _ _ | discard _ | empty _ | drop _ =>
    simp [Equiv.symm_apply_eq]
  | println _ _ ih => exact ih
  | par _ _ ihp ihq =>
    simp [ihp, ihq]
  | cut x _ _ _ ihp ihq =>
    simp [Finset.mem_union, Finset.mem_erase, ihp, ihq]
    have hne : c ≠ σ x ↔ σ.symm c ≠ x := by
      constructor <;> intro h heq <;> apply h
      · simp [← heq]
      · simp [heq]
    simp [hne]
  | wait x _ ih | letInt x _ _ ih | letStr x _ _ ih | select x _ _ ih
  | affine x _ _ ih | use x _ ih | weaken x _ ih =>
    simp [Finset.mem_insert, ih]
    have heq : c = σ x ↔ σ.symm c = x := σ.symm_apply_eq.symm
    simp [heq]
  | offer x _ ihbs =>
    simp [Finset.mem_insert, ihbs]
    have heq : c = σ x ↔ σ.symm c = x := σ.symm_apply_eq.symm
    simp [heq]
  | share _ x _ _ ihp ihq | shareExp x _ _ ihp ihq =>
    simp [Finset.mem_insert, Finset.mem_union, ihp, ihq]
    have heq : c = σ x ↔ σ.symm c = x := σ.symm_apply_eq.symm
    simp [heq]
  | send x y _ _ ihp ihq | put x y _ _ ihp ihq =>
    simp [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, ihp, ihq]
    have h1 : c = σ x ↔ σ.symm c = x := σ.symm_apply_eq.symm
    have h2 : c ≠ σ y ↔ σ.symm c ≠ y := not_congr σ.symm_apply_eq.symm
    simp [h1, h2]
  | recv x y _ ih | cell x y _ ih | take x y _ ih | bang x y _ ih | call x y _ ih =>
    simp [Finset.mem_insert, Finset.mem_erase, ih]
    have h1 : c = σ x ↔ σ.symm c = x := σ.symm_apply_eq.symm
    have h2 : c ≠ σ y ↔ σ.symm c ≠ y := not_congr σ.symm_apply_eq.symm
    simp [h1, h2]
  | nil => simp [Process.perm.permBranches, Process.freeChans.freeChansBranches]
  | cons pr rest ihpr ihrest =>
    cases pr
    simp [Process.perm.permBranches, Process.freeChans.freeChansBranches, ihpr, ihrest]
  | mk _ _ ihp => exact ihp

/-- Applying `σ` to `c` inside `p.perm σ` preserves free-channel membership. -/
@[simp]
theorem Process.mem_freeChans_perm_apply (σ : Equiv.Perm Chan) (p : Process) (c : Chan) :
    σ c ∈ (p.perm σ).freeChans ↔ c ∈ p.freeChans := by
  rw [Process.mem_freeChans_perm, Equiv.symm_apply_apply]

private def PureShareCtx.perm (σ : Equiv.Perm Chan) (S : PureShareCtx) : PureShareCtx :=
  S.map (fun pr ↦ (pr.1, pr.2.perm σ))

private theorem CtxFrame.fill_perm (σ : Equiv.Perm Chan) (f : CtxFrame) (p : Process) :
    (f.fill p).perm σ = (f.perm σ).fill (p.perm σ) := by
  cases f <;> rfl

private theorem LinearCtx.fill_perm (σ : Equiv.Perm Chan) (E : LinearCtx) (p : Process) :
    (LinearCtx.fill E p).perm σ = LinearCtx.fill (LinearCtx.perm σ E) (p.perm σ) := by
  induction E with
  | nil => rfl
  | cons f rest ih =>
    change (f.fill (LinearCtx.fill rest p)).perm σ =
      (f.perm σ).fill (LinearCtx.fill (LinearCtx.perm σ rest) (p.perm σ))
    rw [CtxFrame.fill_perm, ih]

private theorem PureShareCtx.fill_perm (σ : Equiv.Perm Chan) (c : Chan) (locked : Bool)
    (S : PureShareCtx) (p : Process) :
    (PureShareCtx.fill c locked S p).perm σ =
      PureShareCtx.fill (σ c) locked (PureShareCtx.perm σ S) (p.perm σ) := by
  induction S with
  | nil => rfl
  | cons pr rest ih =>
    cases pr with
    | mk b s =>
      cases b <;> simp [PureShareCtx.perm, ih]

private theorem CtxFrame.mem_spineCut_perm (σ : Equiv.Perm Chan) (f : CtxFrame) (y : Chan) :
    y ∈ (f.perm σ).spineCut ↔ σ.symm y ∈ f.spineCut := by
  cases f <;> simp [Equiv.symm_apply_eq]

private theorem LinearCtx.mem_spineCuts_perm (σ : Equiv.Perm Chan) (E : LinearCtx) (y : Chan) :
    y ∈ LinearCtx.spineCuts (LinearCtx.perm σ E) ↔ σ.symm y ∈ LinearCtx.spineCuts E := by
  induction E with
  | nil => simp
  | cons f rest ih =>
    change y ∈ (f.perm σ).spineCut ∪ LinearCtx.spineCuts (LinearCtx.perm σ rest) ↔
      σ.symm y ∈ f.spineCut ∪ LinearCtx.spineCuts rest
    simp [CtxFrame.mem_spineCut_perm, ih]

/-- Linear extraction is equivariant under channel bijections `Equiv.Perm Chan`. -/
theorem ExtractLinear.perm (σ : Equiv.Perm Chan) {x : Chan} {p : Process}
    {E : LinearCtx} {act : Process} (h : ExtractLinear x p E act) :
    ExtractLinear (σ x) (p.perm σ) (LinearCtx.perm σ E) (act.perm σ) := by
  induction h with
  | hole p => exact .hole (p.perm σ)
  | parL hx _ ih =>
    exact .parL (by simpa using hx) ih
  | parR hx _ ih =>
    exact .parR (by simpa using hx) ih
  | cutL hne hx _ ih =>
    exact .cutL (fun h ↦ hne (σ.injective h)) (by simpa using hx) ih
  | @cutL_swap y w a p₀ q₀ E₀ act₀ hyx hwx hxq hwp hwq _ ih =>
    rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp] at ih
    have hqeq : (q₀.perm (Equiv.swap y w)).perm σ =
        (q₀.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simpa [hqeq] using ExtractLinear.cutL_swap (fun h ↦ hyx (σ.injective h))
      (fun h ↦ hwx (σ.injective h))
      (by simpa using hxq) (by simpa using hwp) (by simpa using hwq) ih
  | cutR hne hx _ ih =>
    exact .cutR (fun h ↦ hne (σ.injective h)) (by simpa using hx) ih
  | @cutR_swap y w a p₀ q₀ E₀ act₀ hyx hwx hxp hwp hwq _ ih =>
    rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp] at ih
    have hpeq : (p₀.perm (Equiv.swap y w)).perm σ =
        (p₀.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simpa [hpeq] using ExtractLinear.cutR_swap (fun h ↦ hyx (σ.injective h))
      (fun h ↦ hwx (σ.injective h))
      (by simpa using hxp) (by simpa using hwp) (by simpa using hwq) ih
  | shareL hne hx _ ih =>
    exact .shareL (fun h ↦ hne (σ.injective h)) (by simpa using hx) ih
  | shareR hne hx _ ih =>
    exact .shareR (fun h ↦ hne (σ.injective h)) (by simpa using hx) ih
  | shareExpL hne hx _ ih =>
    exact .shareExpL (fun h ↦ hne (σ.injective h)) (by simpa using hx) ih
  | shareExpR hne hx _ ih =>
    exact .shareExpR (fun h ↦ hne (σ.injective h)) (by simpa using hx) ih

private theorem ExtractShare.perm (σ : Equiv.Perm Chan) {c : Chan} {locked : Bool} {p : Process}
    {E : LinearCtx} {S : PureShareCtx} {act : Process} (h : ExtractShare c locked p E S act) :
    ExtractShare (σ c) locked (p.perm σ) (LinearCtx.perm σ E)
      (PureShareCtx.perm σ S) (act.perm σ) := by
  induction h with
  | base hex => exact .base (hex.perm σ)
  | shareSameL _ hsp ih =>
    refine .shareSameL ih (fun y hy hm ↦ ?_)
    rw [LinearCtx.mem_spineCuts_perm] at hy
    rw [Process.mem_freeChans_perm] at hm
    exact hsp (σ.symm y) hy hm
  | shareSameR _ hsp ih =>
    refine .shareSameR ih (fun y hy hm ↦ ?_)
    rw [LinearCtx.mem_spineCuts_perm] at hy
    rw [Process.mem_freeChans_perm] at hm
    exact hsp (σ.symm y) hy hm
  | parL hc _ ih => exact .parL (by simpa using hc) ih
  | parR hc _ ih => exact .parR (by simpa using hc) ih
  | cutL hne hc _ ih => exact .cutL (fun h ↦ hne (σ.injective h)) (by simpa using hc) ih
  | @cutL_swap y w a p₀ q₀ E₀ S₀ act₀ hyc hwc hcq hwp hwq _ ih =>
    rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp] at ih
    have hqeq : (q₀.perm (Equiv.swap y w)).perm σ =
        (q₀.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simpa [hqeq] using ExtractShare.cutL_swap (fun h ↦ hyc (σ.injective h))
      (fun h ↦ hwc (σ.injective h))
      (by simpa using hcq) (by simpa using hwp) (by simpa using hwq) ih
  | cutR hne hc _ ih => exact .cutR (fun h ↦ hne (σ.injective h)) (by simpa using hc) ih
  | @cutR_swap y w a p₀ q₀ E₀ S₀ act₀ hyc hwc hcp hwp hwq _ ih =>
    rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp] at ih
    have hpeq : (p₀.perm (Equiv.swap y w)).perm σ =
        (p₀.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simpa [hpeq] using ExtractShare.cutR_swap (fun h ↦ hyc (σ.injective h))
      (fun h ↦ hwc (σ.injective h))
      (by simpa using hcp) (by simpa using hwp) (by simpa using hwq) ih
  | shareOtherL hne hc _ ih =>
    exact .shareOtherL (fun h ↦ hne (σ.injective h)) (by simpa using hc) ih
  | shareOtherR hne hc _ ih =>
    exact .shareOtherR (fun h ↦ hne (σ.injective h)) (by simpa using hc) ih
  | shareExpL hne hc _ ih =>
    exact .shareExpL (fun h ↦ hne (σ.injective h)) (by simpa using hc) ih
  | shareExpR hne hc _ ih =>
    exact .shareExpR (fun h ↦ hne (σ.injective h)) (by simpa using hc) ih

private theorem disposeEnv_perm (σ : Equiv.Perm Chan) (env : List (Chan × Bool)) :
    (disposeEnv env).perm σ = disposeEnv (env.map (fun e ↦ (σ e.1, e.2))) := by
  induction env with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | mk c b =>
      cases b <;> simp [ih]

private theorem disposePayload_perm (σ : Equiv.Perm Chan) (y : Chan) (a : SessTy) :
    (disposePayload y a).perm σ = disposePayload (σ y) a := by
  cases a <;> rfl

private theorem principalRedex_perm (σ : Equiv.Perm Chan) {x : Chan} {a : SessTy}
    {p q r : Process} (h : PrincipalRedex x a p q r) :
    PrincipalRedex (σ x) a (p.perm σ) (q.perm σ) (r.perm σ) := by
  induction h with
  | @fwdL y a' q' hne hyq =>
    rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    exact .fwdL (fun h ↦ hne (σ.injective h)) (by simpa using hyq)
  | @fwdL' y a' q' hne hyq =>
    rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    exact .fwdL' (fun h ↦ hne (σ.injective h)) (by simpa using hyq)
  | closeWait => exact .closeWait
  | valInt =>
    simpa [Process.perm_substInt] using PrincipalRedex.valInt
  | valStr =>
    simpa [Process.perm_substStr] using PrincipalRedex.valStr
  | @sendRecv y z w a' b' p₁ p₂ q' hwx hwy hwz hwp₁ hwq =>
    have h1 : (p₁.perm (Equiv.swap y w)).perm σ =
        (p₁.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    have h2 : (q'.perm (Equiv.swap z w)).perm σ =
        (q'.perm σ).perm (Equiv.swap (σ z) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simpa [h1, h2] using PrincipalRedex.sendRecv (fun h ↦ hwx (σ.injective h))
      (fun h ↦ hwy (σ.injective h))
      (fun h ↦ hwz (σ.injective h)) (by simpa using hwp₁) (by simpa using hwq)
  | @selectOffer lbl a' bs p' q' ps hlook hqlook =>
    refine .selectOffer hlook ?_
    rw [Process.permBranches_eq_map, lookup_map_snd, hqlook]; rfl
  | affineUse => exact .affineUse
  | affineDiscard =>
    simpa [disposeEnv_perm] using PrincipalRedex.affineDiscard
  | cellDrop hdisp =>
    simpa [disposePayload_perm] using PrincipalRedex.cellDrop hdisp
  | @bangCall y z w a' p' q' hwx hwy hwz hwp' hwq' =>
    have h1 : (p'.perm (Equiv.swap y w)).perm σ =
        (p'.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    have h2 : (q'.perm (Equiv.swap z w)).perm σ =
        (q'.perm σ).perm (Equiv.swap (σ z) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simpa [h1, h2] using PrincipalRedex.bangCall (fun h ↦ hwx (σ.injective h))
      (fun h ↦ hwy (σ.injective h))
      (fun h ↦ hwz (σ.injective h)) (by simpa using hwp') (by simpa using hwq')
  | bangWeaken => exact .bangWeaken
  | bangShare => exact .bangShare
  | symm _ ih => exact .symm ih

/-- Operational semantics `Step` is equivariant under every channel bijection `σ`. -/
theorem step_perm (σ : Equiv.Perm Chan) {p q : Process} {μ : StepLabel}
    (h : Step p μ q) : Step (p.perm σ) μ (q.perm σ) := by
  induction h with
  | println _ _ => exact .println _ _
  | parZeroL _ => exact .parZeroL _
  | parZeroR _ => exact .parZeroR _
  | parL _ ih => exact .parL ih
  | parR _ ih => exact .parR ih
  | cutL _ ih => exact .cutL ih
  | cutR _ ih => exact .cutR ih
  | shareL _ ih => exact .shareL ih
  | shareR _ ih => exact .shareR ih
  | shareExpL _ ih => exact .shareExpL ih
  | shareExpR _ ih => exact .shareExpR ih
  | shareDropL hex hsp =>
    rw [LinearCtx.fill_perm]
    exact .shareDropL (hex.perm σ) (fun y hy hm ↦ by
      rw [LinearCtx.mem_spineCuts_perm] at hy
      rw [Process.mem_freeChans_perm] at hm
      exact hsp (σ.symm y) hy hm)
  | shareDropR hex hsp =>
    rw [LinearCtx.fill_perm]
    exact .shareDropR (hex.perm σ) (fun y hy hm ↦ by
      rw [LinearCtx.mem_spineCuts_perm] at hy
      rw [Process.mem_freeChans_perm] at hm
      exact hsp (σ.symm y) hy hm)
  | cutPrincipal hex₁ hex₂ hsp₁ hsp₂ hred =>
    rw [LinearCtx.fill_perm, LinearCtx.fill_perm]
    exact .cutPrincipal (hex₁.perm σ) (hex₂.perm σ)
      (fun y hy hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hy; rw [Process.mem_freeChans_perm] at hm
        exact hsp₁ (σ.symm y) hy hm)
      (fun y hy hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hy; rw [Process.mem_freeChans_perm] at hm
        exact hsp₂ (σ.symm y) hy hm)
      (principalRedex_perm σ hred)
  | @cutCellTakeL c y z w a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ hsp₁ hsp₂ hwc hwy hwz hwC hwQ =>
    have h1 : (C.perm (Equiv.swap y w)).perm σ =
        (C.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    have h2 : (Q.perm (Equiv.swap z w)).perm σ =
        (Q.perm σ).perm (Equiv.swap (σ z) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simp [LinearCtx.fill_perm, PureShareCtx.fill_perm, h1, h2]
    exact .cutCellTakeL (hex₁.perm σ) (hex₂.perm σ)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu; rw [Process.mem_freeChans_perm] at hm
        exact hsp₁ (σ.symm u) hu hm)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu
        have hm' : u ∈ ((Process.cell c y C).perm σ).freeChans := hm
        rw [Process.mem_freeChans_perm] at hm'
        exact hsp₂ (σ.symm u) hu hm')
      (fun h ↦ hwc (σ.injective h)) (fun h ↦ hwy (σ.injective h))
      (fun h ↦ hwz (σ.injective h)) (by simpa using hwC) (by simpa using hwQ)
  | @cutCellTakeR c y z w a p₀ q₀ C Q E₁ E₂ S hex₁ hex₂ hsp₂ hsp₁ hwc hwy hwz hwC hwQ =>
    have h1 : (C.perm (Equiv.swap y w)).perm σ =
        (C.perm σ).perm (Equiv.swap (σ y) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    have h2 : (Q.perm (Equiv.swap z w)).perm σ =
        (Q.perm σ).perm (Equiv.swap (σ z) (σ w)) := by
      rw [Process.perm_comp, perm_swap_conj, ← Process.perm_comp]
    simp [LinearCtx.fill_perm, PureShareCtx.fill_perm, h1, h2]
    exact .cutCellTakeR (hex₁.perm σ) (hex₂.perm σ)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu; rw [Process.mem_freeChans_perm] at hm
        exact hsp₂ (σ.symm u) hu hm)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu
        have hm' : u ∈ ((Process.cell c y C).perm σ).freeChans := hm
        rw [Process.mem_freeChans_perm] at hm'
        exact hsp₁ (σ.symm u) hu hm')
      (fun h ↦ hwc (σ.injective h)) (fun h ↦ hwy (σ.injective h))
      (fun h ↦ hwz (σ.injective h)) (by simpa using hwC) (by simpa using hwQ)
  | cutCellPutL hex₁ hex₂ hsp₁ hsp₂ =>
    simp [LinearCtx.fill_perm, PureShareCtx.fill_perm]
    exact .cutCellPutL (hex₁.perm σ) (hex₂.perm σ)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu; rw [Process.mem_freeChans_perm] at hm
        exact hsp₁ (σ.symm u) hu hm)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu
        have hm' : u ∈ ((Process.empty _).perm σ).freeChans := hm
        rw [Process.mem_freeChans_perm] at hm'
        exact hsp₂ (σ.symm u) hu hm')
  | cutCellPutR hex₁ hex₂ hsp₂ hsp₁ =>
    simp [LinearCtx.fill_perm, PureShareCtx.fill_perm]
    exact .cutCellPutR (hex₁.perm σ) (hex₂.perm σ)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu; rw [Process.mem_freeChans_perm] at hm
        exact hsp₂ (σ.symm u) hu hm)
      (fun u hu hm ↦ by
        rw [LinearCtx.mem_spineCuts_perm] at hu
        have hm' : u ∈ ((Process.empty _).perm σ).freeChans := hm
        rw [Process.mem_freeChans_perm] at hm'
        exact hsp₁ (σ.symm u) hu hm')

/-! ### Spine-Cut Freshening for `ExtractLinear` and `ExtractShare` -/

/-- Spine-cut freshening for `ExtractLinear`: any linear extraction can alpha-rename its
spine cuts away from an arbitrary finite set `avoid` while preserving any equivariant predicate
`P` on the extracted action. -/
theorem ExtractLinear.freshen_aux :
    ∀ (n : ℕ) {x : Chan} {p : Process} {E : LinearCtx} {act : Process},
      E.length = n → ExtractLinear x p E act →
      ∀ (P : Process → Prop), P act →
      (∀ (σ : Equiv.Perm Chan) q, σ x = x → P q → P (q.perm σ)) →
      ∀ (avoid : Finset Chan),
        ∃ E' act', ExtractLinear x p E' act' ∧ P act' ∧
          (∀ y ∈ LinearCtx.spineCuts E', y ∉ avoid) := by
  intro n
  induction n with
  | zero =>
    intro x p E act hlen hex P hP _ avoid
    cases E with
    | nil => exact ⟨[], act, hex, hP, by simp⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro x p E act hlen hex P hP hP_perm avoid
    cases hex with
    | hole _ => simp at hlen
    | parL hxq hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨E', act', hex', hP', hsp'⟩ := ih hlen hex₀ P hP hP_perm avoid
      exact ⟨.parL _ :: E', act', .parL hxq hex', hP',
        by simpa using hsp'⟩
    | parR hxp hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨E', act', hex', hP', hsp'⟩ := ih hlen hex₀ P hP hP_perm avoid
      exact ⟨.parR _ :: E', act', .parR hxp hex', hP',
        by simpa using hsp'⟩
    | @cutL y a p₀ q₀ E₀ _ hne hxq hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let w := freshChan (avoid ∪ {x, y} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {x, y} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwx : w ≠ x := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w
      have hσx : σ x = x := Equiv.swap_apply_of_ne_of_ne hne.symm hwx.symm
      have hex₁ : ExtractLinear x (p₀.perm σ) (LinearCtx.perm σ E₀) (act.perm σ) := by
        simpa [hσx] using hex₀.perm σ
      have hlen₁ : (LinearCtx.perm σ E₀).length = k := by simp [hlen]
      obtain ⟨E', act', hex', hP', hsp'⟩ :=
        ih hlen₁ hex₁ P (hP_perm σ act hσx hP) hP_perm avoid
      refine ⟨.cutL w a (q₀.perm σ) :: E', act',
        .cutL_swap hne hwx hxq hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | @cutL_swap y w₀ a p₀ q₀ E₀ _ hyx hw₀x hxq hw₀p hw₀q hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let w := freshChan (avoid ∪ {x, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {x, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwx : w ≠ x := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w * Equiv.swap y w₀
      have hσx : σ x = x := by
        simp [σ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hyx.symm hw₀x.symm,
          Equiv.swap_apply_of_ne_of_ne hyx.symm hwx.symm]
      have hpeq : (p₀.perm (Equiv.swap y w₀)).perm σ = p₀.perm (Equiv.swap y w) := by
        rw [Process.perm_comp]
        congr 1
        simp [σ, mul_assoc]
      have hex₁ : ExtractLinear x (p₀.perm (Equiv.swap y w))
          (LinearCtx.perm σ E₀) (act.perm σ) := by
        simpa [hσx, hpeq] using hex₀.perm σ
      have hlen₁ : (LinearCtx.perm σ E₀).length = k := by simp [hlen]
      obtain ⟨E', act', hex', hP', hsp'⟩ :=
        ih hlen₁ hex₁ P (hP_perm σ act hσx hP) hP_perm avoid
      refine ⟨.cutL w a (q₀.perm (Equiv.swap y w)) :: E', act',
        .cutL_swap hyx hwx hxq hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | @cutR y a p₀ q₀ E₀ _ hne hxp hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let w := freshChan (avoid ∪ {x, y} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {x, y} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwx : w ≠ x := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w
      have hσx : σ x = x := Equiv.swap_apply_of_ne_of_ne hne.symm hwx.symm
      have hex₁ : ExtractLinear x (q₀.perm σ) (LinearCtx.perm σ E₀) (act.perm σ) := by
        simpa [hσx] using hex₀.perm σ
      have hlen₁ : (LinearCtx.perm σ E₀).length = k := by simp [hlen]
      obtain ⟨E', act', hex', hP', hsp'⟩ :=
        ih hlen₁ hex₁ P (hP_perm σ act hσx hP) hP_perm avoid
      refine ⟨.cutR w a (p₀.perm σ) :: E', act',
        .cutR_swap hne hwx hxp hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | @cutR_swap y w₀ a p₀ q₀ E₀ _ hyx hw₀x hxp hw₀p hw₀q hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let w := freshChan (avoid ∪ {x, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {x, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwx : w ≠ x := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w * Equiv.swap y w₀
      have hσx : σ x = x := by
        simp [σ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hyx.symm hw₀x.symm,
          Equiv.swap_apply_of_ne_of_ne hyx.symm hwx.symm]
      have hqeq : (q₀.perm (Equiv.swap y w₀)).perm σ = q₀.perm (Equiv.swap y w) := by
        rw [Process.perm_comp]
        congr 1
        simp [σ, mul_assoc]
      have hex₁ : ExtractLinear x (q₀.perm (Equiv.swap y w))
          (LinearCtx.perm σ E₀) (act.perm σ) := by
        simpa [hσx, hqeq] using hex₀.perm σ
      have hlen₁ : (LinearCtx.perm σ E₀).length = k := by simp [hlen]
      obtain ⟨E', act', hex', hP', hsp'⟩ :=
        ih hlen₁ hex₁ P (hP_perm σ act hσx hP) hP_perm avoid
      refine ⟨.cutR w a (p₀.perm (Equiv.swap y w)) :: E', act',
        .cutR_swap hyx hwx hxp hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | shareL hne hxq hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨E', act', hex', hP', hsp'⟩ := ih hlen hex₀ P hP hP_perm avoid
      exact ⟨.shareL _ _ _ :: E', act', .shareL hne hxq hex', hP',
        by simpa using hsp'⟩
    | shareR hne hxp hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨E', act', hex', hP', hsp'⟩ := ih hlen hex₀ P hP hP_perm avoid
      exact ⟨.shareR _ _ _ :: E', act', .shareR hne hxp hex', hP',
        by simpa using hsp'⟩
    | shareExpL hne hxq hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨E', act', hex', hP', hsp'⟩ := ih hlen hex₀ P hP hP_perm avoid
      exact ⟨.shareExpL _ _ :: E', act', .shareExpL hne hxq hex', hP',
        by simpa using hsp'⟩
    | shareExpR hne hxp hex₀ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨E', act', hex', hP', hsp'⟩ := ih hlen hex₀ P hP hP_perm avoid
      exact ⟨.shareExpR _ _ :: E', act', .shareExpR hne hxp hex', hP',
        by simpa using hsp'⟩

/-- Spine-cut freshening for `ExtractShare`: any shared extraction can alpha-rename its
spine cuts away from an arbitrary finite set `avoid` while preserving any equivariant predicate
`P` on the extracted action. -/
theorem ExtractShare.freshen_aux :
    ∀ (n : ℕ) {c : Chan} {locked : Bool} {p : Process}
      {E : LinearCtx} {S : PureShareCtx} {act : Process},
      E.length + S.length = n → ExtractShare c locked p E S act →
      ∀ (P : Process → Prop), P act →
      (∀ (σ : Equiv.Perm Chan) q, σ c = c → P q → P (q.perm σ)) →
      ∀ (avoid : Finset Chan),
        ∃ E' S' act', ExtractShare c locked p E' S' act' ∧ P act' ∧
          (∀ y ∈ LinearCtx.spineCuts E', y ∉ avoid) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c locked p E S act hlen hex P hP hP_perm avoid
    cases hex with
    | base hexL =>
      obtain ⟨E', act', hex', hP', hsp'⟩ :=
        ExtractLinear.freshen_aux E.length rfl hexL P hP hP_perm avoid
      exact ⟨E', [], act', .base hex', hP', hsp'⟩
    | @shareSameL p₀ q₀ _ S₀ _ hex₀ _ =>
      have hlt : E.length + S₀.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E.length + S₀.length) hlt rfl hex₀ P hP hP_perm (avoid ∪ q₀.freeChans)
      exact ⟨E', (true, q₀) :: S', act',
        .shareSameL hex' (fun y hy hm ↦ hsp' y hy (Finset.mem_union_right _ hm)),
        hP', fun y hy hm ↦ hsp' y hy (Finset.mem_union_left _ hm)⟩
    | @shareSameR p₀ q₀ _ S₀ _ hex₀ _ =>
      have hlt : E.length + S₀.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E.length + S₀.length) hlt rfl hex₀ P hP hP_perm (avoid ∪ p₀.freeChans)
      exact ⟨E', (false, p₀) :: S', act',
        .shareSameR hex' (fun y hy hm ↦ hsp' y hy (Finset.mem_union_right _ hm)),
        hP', fun y hy hm ↦ hsp' y hy (Finset.mem_union_left _ hm)⟩
    | @parL p₀ q₀ E₀ _ _ hcq hex₀ =>
      have hlt : E₀.length + S.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E₀.length + S.length) hlt rfl hex₀ P hP hP_perm avoid
      exact ⟨.parL q₀ :: E', S', act', .parL hcq hex', hP',
        by simpa using hsp'⟩
    | @parR p₀ q₀ E₀ _ _ hcp hex₀ =>
      have hlt : E₀.length + S.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E₀.length + S.length) hlt rfl hex₀ P hP hP_perm avoid
      exact ⟨.parR p₀ :: E', S', act', .parR hcp hex', hP',
        by simpa using hsp'⟩
    | @cutL y b p₀ q₀ E₀ _ _ hne hcq hex₀ =>
      let w := freshChan (avoid ∪ {c, y} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {c, y} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwc : w ≠ c := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w
      have hσc : σ c = c := Equiv.swap_apply_of_ne_of_ne hne.symm hwc.symm
      have hex₁ : ExtractShare c locked (p₀.perm σ) (LinearCtx.perm σ E₀)
          (PureShareCtx.perm σ S) (act.perm σ) := by
        simpa [hσc] using hex₀.perm σ
      have hlt : (LinearCtx.perm σ E₀).length + (PureShareCtx.perm σ S).length < n := by
        simp [PureShareCtx.perm, ← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih _ hlt rfl hex₁ P (hP_perm σ act hσc hP) hP_perm avoid
      refine ⟨.cutL w b (q₀.perm σ) :: E', S', act',
        .cutL_swap hne hwc hcq hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | @cutL_swap y w₀ b p₀ q₀ E₀ _ _ hyc hw₀c hcq hw₀p hw₀q hex₀ =>
      let w := freshChan (avoid ∪ {c, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {c, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwc : w ≠ c := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w * Equiv.swap y w₀
      have hσc : σ c = c := by
        simp [σ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hyc.symm hw₀c.symm,
          Equiv.swap_apply_of_ne_of_ne hyc.symm hwc.symm]
      have hpeq : (p₀.perm (Equiv.swap y w₀)).perm σ = p₀.perm (Equiv.swap y w) := by
        rw [Process.perm_comp]; congr 1; simp [σ, mul_assoc]
      have hex₁ : ExtractShare c locked (p₀.perm (Equiv.swap y w)) (LinearCtx.perm σ E₀)
          (PureShareCtx.perm σ S) (act.perm σ) := by
        simpa [hσc, hpeq] using hex₀.perm σ
      have hlt : (LinearCtx.perm σ E₀).length + (PureShareCtx.perm σ S).length < n := by
        simp [PureShareCtx.perm, ← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih _ hlt rfl hex₁ P (hP_perm σ act hσc hP) hP_perm avoid
      refine ⟨.cutL w b (q₀.perm (Equiv.swap y w)) :: E', S', act',
        .cutL_swap hyc hwc hcq hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | @cutR y b p₀ q₀ E₀ _ _ hne hcp hex₀ =>
      let w := freshChan (avoid ∪ {c, y} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {c, y} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwc : w ≠ c := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w
      have hσc : σ c = c := Equiv.swap_apply_of_ne_of_ne hne.symm hwc.symm
      have hex₁ : ExtractShare c locked (q₀.perm σ) (LinearCtx.perm σ E₀)
          (PureShareCtx.perm σ S) (act.perm σ) := by
        simpa [hσc] using hex₀.perm σ
      have hlt : (LinearCtx.perm σ E₀).length + (PureShareCtx.perm σ S).length < n := by
        simp [PureShareCtx.perm, ← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih _ hlt rfl hex₁ P (hP_perm σ act hσc hP) hP_perm avoid
      refine ⟨.cutR w b (p₀.perm σ) :: E', S', act',
        .cutR_swap hne hwc hcp hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | @cutR_swap y w₀ b p₀ q₀ E₀ _ _ hyc hw₀c hcp hw₀p hw₀q hex₀ =>
      let w := freshChan (avoid ∪ {c, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans)
      have hw : w ∉ avoid ∪ {c, y, w₀} ∪ p₀.freeChans ∪ q₀.freeChans := freshChan_not_mem _
      have hw_av : w ∉ avoid := fun h ↦ hw (by simp [h])
      have hwc : w ≠ c := fun h ↦ hw (by simp [h])
      have hwp : w ∉ p₀.freeChans := fun h ↦ hw (by simp [h])
      have hwq : w ∉ q₀.freeChans := fun h ↦ hw (by simp [h])
      let σ := Equiv.swap y w * Equiv.swap y w₀
      have hσc : σ c = c := by
        simp [σ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hyc.symm hw₀c.symm,
          Equiv.swap_apply_of_ne_of_ne hyc.symm hwc.symm]
      have hqeq : (q₀.perm (Equiv.swap y w₀)).perm σ = q₀.perm (Equiv.swap y w) := by
        rw [Process.perm_comp]; congr 1; simp [σ, mul_assoc]
      have hex₁ : ExtractShare c locked (q₀.perm (Equiv.swap y w)) (LinearCtx.perm σ E₀)
          (PureShareCtx.perm σ S) (act.perm σ) := by
        simpa [hσc, hqeq] using hex₀.perm σ
      have hlt : (LinearCtx.perm σ E₀).length + (PureShareCtx.perm σ S).length < n := by
        simp [PureShareCtx.perm, ← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih _ hlt rfl hex₁ P (hP_perm σ act hσc hP) hP_perm avoid
      refine ⟨.cutR w b (p₀.perm (Equiv.swap y w)) :: E', S', act',
        .cutR_swap hyc hwc hcp hwp hwq hex', hP', ?_⟩
      intro u hu
      simp at hu
      exact hu.elim (fun h ↦ h ▸ hw_av) (hsp' u)
    | @shareOtherL m d p₀ q₀ E₀ _ _ hne hcq hex₀ =>
      have hlt : E₀.length + S.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E₀.length + S.length) hlt rfl hex₀ P hP hP_perm avoid
      exact ⟨.shareL m d q₀ :: E', S', act', .shareOtherL hne hcq hex', hP',
        by simpa using hsp'⟩
    | @shareOtherR m d p₀ q₀ E₀ _ _ hne hcp hex₀ =>
      have hlt : E₀.length + S.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E₀.length + S.length) hlt rfl hex₀ P hP hP_perm avoid
      exact ⟨.shareR m d p₀ :: E', S', act', .shareOtherR hne hcp hex', hP',
        by simpa using hsp'⟩
    | @shareExpL d p₀ q₀ E₀ _ _ hne hcq hex₀ =>
      have hlt : E₀.length + S.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E₀.length + S.length) hlt rfl hex₀ P hP hP_perm avoid
      exact ⟨.shareExpL d q₀ :: E', S', act', .shareExpL hne hcq hex', hP',
        by simpa using hsp'⟩
    | @shareExpR d p₀ q₀ E₀ _ _ hne hcp hex₀ =>
      have hlt : E₀.length + S.length < n := by simp [← hlen]
      obtain ⟨E', S', act', hex', hP', hsp'⟩ :=
        ih (E₀.length + S.length) hlt rfl hex₀ P hP hP_perm avoid
      exact ⟨.shareExpR d p₀ :: E', S', act', .shareExpR hne hcp hex', hP',
        by simpa using hsp'⟩


end Papers.arxiv_2505_20848
