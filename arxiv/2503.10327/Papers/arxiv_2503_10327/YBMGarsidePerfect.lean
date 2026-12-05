module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import Papers.arxiv_2503_10327.YBMGarsideFamily
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Co-Terminal Garside Family Characterization, Perfection, and Boundedness

Formalization of the second part of Section 5.4 (lines 1450–1519: `\label{eqn:tildeomega}`,
perfection of the minimal Garside family `E`, and `\label{cor:bounded}`)
of Davide Ferri and Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang--Baxter maps*
(`arXiv:2503.10327`): the dual co-initial tuple `ybmTildeY`, the LC/RC compatibility identity
`tildeOmega_eq_omega_ybm`, prefix-suffix factorization `tildeDeltaPath_split_deltaPath_ybm`,
the identification `Δ̃_J = Δ_{J̃}` (`ybmTildeDelta_eq_ybmDelta`), the co-terminal description of
`ybmGarsideFamily σ`, perfection of `ybmGarsideFamily σ`, existence of
proper-inclusion criterion. All declarations live inside
`namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Dual co-initial tuple and `\label{eqn:tildeomega}`**: `ybmTildeDeltaTupleSource`,
  `ybmTildeDeltaTupleSource_def`, `ybmTildeY_source_eq`, `ybmTildeY`, `ybmTildeY_def`,
  `tildeOmega_moveToStart_eq_ybmTildeY`, `ybmTildeY_injective`, `tildeOmega_eq_omega_ybm`,
  `tildeDeltaPath_split_deltaPath_ybm`, `tildeDeltaPath_eq_deltaPath_ybm`,
  `ybmTildeDelta_eq_ybmDelta`, `ybmGarsideFamily_ybmTildeDelta`.
* **Proposition `\label{prop:Deltas1}`**: `ybmGarsideFamily_iff_exists_costar_finset`,
  `ybmGarsideFamily_iff_tildeDelta`.
* **Perfection of `E`**: `isPerfectGarsideFamily_ybmGarsideFamily`.
* **Corollary `\label{cor:bounded}`**: `exists_structCatLength_eq`,
  `structCatLength_le_of_ybmGarsideFamily`, `exists_not_ybmGarsideFamily`,
  `ybmGarsideFamily_ne_top`.
* **Witness**: `witness_codiscreteBoolXorYBM_perfect_bounded`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - Section 5.4 (`\label{eqn:tildeomega}`, unlabelled perfection corollary,
    and `\label{cor:bounded}`).

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver Opposite

/-! ### Section 1: Dual Co-Initial Tuple and `\label{eqn:tildeomega}` -/

section DualTildeOmegaAndDelta

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

private lemma ybmBulletRel_sound_pair (hRND : IsRightNondegenerate σ) ⦃a b c w : V⦄
    (x : a ⟶ c) (y : b ⟶ c) (xy : w ⟶ b) (yx : w ⟶ a)
    (hxy : ybmLStar hRND x y = some ⟨w, xy⟩) (hyx : ybmLStar hRND y x = some ⟨w, yx⟩) :
    (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
        ((xy.toPath.comp y.toPath : Quiver.Path w c) : (Paths.of V).obj w ⟶ (Paths.of V).obj c) =
      (CategoryTheory.Quotient.functor (ybmBulletRel hRND)).map
        ((yx.toPath.comp x.toPath : Quiver.Path w c) :
          (Paths.of V).obj w ⟶ (Paths.of V).obj c) := by
  rw [ybmLStar_apply, ybmBullet_apply] at hxy hyx
  by_cases hne : Quiver.Costar.mk y = Quiver.Costar.mk x
  · obtain ⟨rfl, hyx'⟩ := Sigma.mk.inj hne
    obtain rfl := eq_of_heq hyx'
    have heq : xy = yx := eq_of_heq (Sigma.mk.inj (Option.some.inj (hxy.symm.trans hyx))).2
    rw [heq]
  · exact CategoryTheory.Quotient.sound (ybmBulletRel hRND)
      (ybmBulletRel.swap y x xy yx hne (Option.some.inj hxy) (Option.some.inj hyx))

private lemma perm_eq_extendStartPerm_zero {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hz : τ 0 = 0) : ∃ π : Equiv.Perm (Fin n), extendStartPerm π = τ := by
  have hc : ∀ j : Fin n, τ j.succ ≠ 0 :=
    fun j h ↦ Fin.succ_ne_zero j (τ.injective (h.trans hz.symm))
  have hcS : ∀ j : Fin n, τ.symm j.succ ≠ 0 := fun j h ↦
    Fin.succ_ne_zero j (τ.symm.injective (h.trans (τ.symm_apply_eq.mpr hz.symm).symm))
  refine ⟨⟨fun j ↦ (τ j.succ).pred (hc j), fun j ↦ (τ.symm j.succ).pred (hcS j),
    fun _ ↦ Fin.succ_injective _ (by simp), fun _ ↦ Fin.succ_injective _ (by simp)⟩,
    Equiv.ext fun i ↦ by induction i using Fin.cases <;> simp [hz]⟩

private noncomputable def moveToStartEquiv {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (moveToStartFun i)
    (Finite.injective_iff_bijective.mp (moveToStartFun_injective i))

private lemma moveToStartEquiv_apply {n : ℕ} (i j : Fin (n + 1)) :
    moveToStartEquiv i j = moveToStartFun i j := rfl

private lemma tildeOmega_comp_perm_moveToStart
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) [IsWeakLC lstar]
    {c : V} {n : ℕ} (ys : Fin (n + 1) → Quiver.Costar c) (sw : Equiv.Perm (Fin (n + 1)))
    (m : Fin (n + 1)) :
    tildeOmega lstar (fun j ↦ ys (sw (moveToStartFun m j))) =
      tildeOmega lstar (fun j ↦ ys (moveToStartFun (sw m) j)) := by
  let e₁ : Equiv.Perm (Fin (n + 1)) := sw * moveToStartEquiv m
  let e₂ : Equiv.Perm (Fin (n + 1)) := moveToStartEquiv (sw m)
  let τ : Equiv.Perm (Fin (n + 1)) := e₂.symm * e₁
  have hz : τ 0 = 0 := by
    dsimp only [τ, e₁, e₂, Equiv.Perm.mul_apply]
    rw [Equiv.symm_apply_eq]
    simp only [moveToStartEquiv_apply, moveToStartFun_zero]
  obtain ⟨π, hπ⟩ := perm_eq_extendStartPerm_zero τ hz
  have heq : (fun j ↦ ys (sw (moveToStartFun m j))) =
      fun j ↦ ys (moveToStartFun (sw m) (extendStartPerm π j)) := funext fun j ↦ by
    rw [hπ]
    change ys (e₁ j) = ys (e₂ ((e₂.symm * e₁) j))
    simp
  rw [heq]
  exact tildeOmega_perm lstar π (fun j ↦ ys (moveToStartFun (sw m) j))

private lemma omega_eq_of_total_eq (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) →
    Option (Quiver.Star b)) {v₁ v₂ : V} {k : ℕ} {xs₁ : Fin (k + 1) → Quiver.Star v₁}
    {xs₂ : Fin (k + 1) → Quiver.Star v₂} (hv : v₁ = v₂)
    (h : ∀ j, (Quiver.Total.mk v₁ (xs₁ j).1 (xs₁ j).2 : Quiver.Total V) =
      Quiver.Total.mk v₂ (xs₂ j).1 (xs₂ j).2) :
    omega star xs₁ = omega star xs₂ := by
  subst hv
  have hx : xs₁ = xs₂ := funext fun j ↦ by
    obtain ⟨_, h2, h3⟩ := Quiver.Total.ext_iff.mp (h j)
    exact Sigma.ext h2 h3
  rw [hx]

private lemma costarRevOp_cons {c : V} {n : ℕ} (x : Quiver.Costar c)
    (xs : Fin n → Quiver.Costar c) :
    costarRevOp (Fin.cons x xs) = Fin.snoc (costarRevOp xs) (costarEquivStarOp c x) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [costarRevOp_apply, Fin.snoc_last, Fin.rev_last]
    rfl
  | cast l =>
    rw [costarRevOp_apply, Fin.snoc_castSucc, costarRevOp_apply, Fin.rev_castSucc]
    rfl

private lemma tildeOmega_ne_of_cons
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) [IsWeakLC lstar]
    [IsLeftInjectiveWeakCoRC (lstarToBullet lstar)]
    (hdef : IsSomeOnDistinctCo (lstarToBullet lstar)) {c : V} {n : ℕ}
    {xs : Fin n → Quiver.Costar c} (hxs : Function.Injective xs) {x y : Quiver.Costar c}
    (hx : x ∉ Set.range xs) (hy : y ∉ Set.range xs) (hxy : x ≠ y) :
    ∃ tx ty : Quiver.Total V,
      tildeOmega lstar (Fin.cons x xs) = some tx ∧
      tildeOmega lstar (Fin.cons y xs) = some ty ∧
      tx.right = ty.right ∧ tx ≠ ty := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  let _ := (isLeftInjectiveWeakCoRC_iff_op (lstarToBullet lstar)).mp inferInstance
  have hdef' := (isSomeOnDistinct_bulletOp_iff (lstarToBullet lstar)).mpr hdef
  have hx' : costarEquivStarOp c x ∉ Set.range (costarRevOp xs) := fun ⟨i, hi⟩ ↦ by
    rw [costarRevOp_apply] at hi
    exact hx ⟨i.rev, (costarEquivStarOp c).injective hi⟩
  have hy' : costarEquivStarOp c y ∉ Set.range (costarRevOp xs) := fun ⟨i, hi⟩ ↦ by
    rw [costarRevOp_apply] at hi
    exact hy ⟨i.rev, (costarEquivStarOp c).injective hi⟩
  have hxy' : costarEquivStarOp c x ≠ costarEquivStarOp c y :=
    fun h ↦ hxy ((costarEquivStarOp c).injective h)
  obtain ⟨tx', ty', htx', hty', hleft', hne'⟩ :=
    omega_ne_of_snoc (bulletOp (lstarToBullet lstar)) hdef' (costarRevOp_injective hxs)
      hx' hy' hxy'
  rw [← costarRevOp_cons, ← tildeOmega_eq_op_omega] at htx' hty'
  obtain ⟨tx, htx, hftx⟩ := Option.map_eq_some_iff.mp htx'
  obtain ⟨ty, hty, hfty⟩ := Option.map_eq_some_iff.mp hty'
  refine ⟨tx, ty, htx, hty, ?_, fun h ↦ hne' (hftx.symm.trans (by rw [h]; exact hfty))⟩
  have hl := (congrArg Quiver.Total.left hftx).trans
    (hleft'.trans (congrArg Quiver.Total.left hfty).symm)
  exact Opposite.op_injective hl

private lemma tildeOmega_right_eq_of_tail
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) [IsWeakLC lstar]
    {c : V} {n : ℕ} {y₁ y₂ : Fin (n + 1) → Quiver.Costar c} (h : Fin.tail y₁ = Fin.tail y₂)
    {s₁ s₂ : Quiver.Total V} (h₁ : tildeOmega lstar y₁ = some s₁)
    (h₂ : tildeOmega lstar y₂ = some s₂) : s₁.right = s₂.right := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  have ho₁ : omega (bulletOp (lstarToBullet lstar)) (costarRevOp y₁) =
      some (Quiver.Total.mk (op s₁.right) (op s₁.left) s₁.hom.op) := by
    rw [← tildeOmega_eq_op_omega, h₁, Option.map_some]
  have ho₂ : omega (bulletOp (lstarToBullet lstar)) (costarRevOp y₂) =
      some (Quiver.Total.mk (op s₂.right) (op s₂.left) s₂.hom.op) := by
    rw [← tildeOmega_eq_op_omega, h₂, Option.map_some]
  have hinit : Fin.init (costarRevOp y₁) = Fin.init (costarRevOp y₂) := by
    rw [init_costarRevOp, init_costarRevOp, h]
  exact Opposite.op_injective
    (omega_left_eq_of_init (bulletOp (lstarToBullet lstar)) hinit ho₁ ho₂)

private lemma tildeOmega_eq_of_tildeDeltaPath_tail
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) [IsWeakLC lstar]
    {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c} {v : V} {p : Quiver.Path v c}
    (hΔ : tildeDeltaPath lstar (Fin.tail ys) = some ⟨v, p⟩) {u : V} (e : u ⟶ v) :
    tildeOmega lstar ys = some (Quiver.Total.mk u v e) ↔
      pathLStar lstar p (ys 0).2.toPath = some ⟨u, e.toPath⟩ := by
  let _ := (isWeakLC_iff_isWeakRC_op lstar).mp inferInstance
  have hΔ' := (tildeDeltaPath_eq_some_iff_deltaPath lstar _ p).mp hΔ
  dsimp only at hΔ'
  rw [← init_costarRevOp] at hΔ'
  have hlast : costarRevOp ys (Fin.last n) = ⟨op (ys 0).1, (ys 0).2.op⟩ := by
    rw [costarRevOp_apply, Fin.rev_last]
  have hiff := omega_eq_of_deltaPath_init (bulletOp (lstarToBullet lstar)) hΔ' e.op
  rw [hlast] at hiff
  constructor
  · intro h
    obtain ⟨e', he', hps, _⟩ := tildeDeltaPath_eq_some_of_tildeOmega lstar hΔ h
    obtain ⟨_, _, heq⟩ := Quiver.Total.ext_iff.mp he'
    obtain rfl : e = e' := eq_of_heq heq
    exact hps
  · intro h
    have hΔys : tildeDeltaPath lstar ys = some ⟨u, e.toPath.comp p⟩ := by
      rw [tildeDeltaPath_succ, hΔ, Option.bind_some, h, Option.map_some]
    have hΔop := (tildeDeltaPath_eq_some_iff_deltaPath lstar ys _).mp hΔys
    dsimp only at hΔop
    rw [deltaPath_succ, hΔ', Option.bind_some, hlast] at hΔop
    obtain ⟨⟨⟨u'⟩, r⟩, hr, heq⟩ := Option.map_eq_some_iff.mp hΔop
    obtain ⟨hu', hr'⟩ := Sigma.mk.inj heq
    dsimp at hu' hr'
    have hu_eq : u' = u := Opposite.op_injective hu'
    subst u'
    have hrop : r = e.op.toPath := by
      have hcomp : (pathOp p).comp r = (pathOp p).comp e.op.toPath := by
        rw [← pathOp_toPath, ← pathOp_comp]
        exact eq_of_heq hr'
      exact Quiver.Path.comp_inj_right.mp hcomp
    subst hrop
    have ho := hiff.mpr hr
    rw [← tildeOmega_eq_op_omega] at ho
    obtain ⟨t, ht, hft⟩ := Option.map_eq_some_iff.mp ho
    rcases t with ⟨u₀, v₀, e₀⟩
    obtain ⟨hu₀, hv₀, he₀⟩ := Quiver.Total.ext_iff.mp hft
    dsimp at hu₀ hv₀ he₀
    have hvv : v₀ = v := Opposite.op_injective hu₀
    have huu : u₀ = u := Opposite.op_injective hv₀
    subst hvv; subst huu
    obtain rfl : e₀ = e := Quiver.Hom.op_inj (eq_of_heq he₀)
    exact ht

private lemma tildeDeltaPath_cast
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) [IsWeakLC lstar]
    {c : V} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (ys : Fin k₁ → Quiver.Costar c) :
    tildeDeltaPath lstar (fun i : Fin k₂ ↦ ys (Fin.cast hk.symm i)) = tildeDeltaPath lstar ys := by
  subst hk; rfl

/-- Canonical source vertex `Δ̃_n(ys).source` in `V` of an injective tuple
`ys : Fin n → Costar c`. -/
noncomputable def ybmTildeDeltaTupleSource (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {ys : Fin n → Quiver.Costar c}
    (hys : Function.Injective ys) : V :=
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  (Option.get _ (tildeDeltaPath_isSome_of_injective (ybmLStar hRND)
    (isSomeOnDistinctCo_ybmLStar hRND) hys)).1

theorem ybmTildeDeltaTupleSource_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {ys : Fin n → Quiver.Costar c}
    (hys : Function.Injective ys) :
    ybmTildeDeltaTupleSource hYBM hInv hRND hys =
      let _ := isWeakLC_ybmLStar hYBM hInv hRND
      let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
      (Option.get _ (tildeDeltaPath_isSome_of_injective (ybmLStar hRND)
        (isSomeOnDistinctCo_ybmLStar hRND) hys)).1 := by rfl

private lemma tildeDeltaPath_perm_source_eq (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {ys : Fin n → Quiver.Costar c}
    (hys : Function.Injective ys) (π : Equiv.Perm (Fin n)) :
    ybmTildeDeltaTupleSource hYBM hInv hRND (hys.comp π.injective) =
      ybmTildeDeltaTupleSource hYBM hInv hRND hys := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  have hr := tildeDeltaPath_isSome_of_injective (ybmLStar hRND)
    (isSomeOnDistinctCo_ybmLStar hRND) hys
  have hrm := tildeDeltaPath_isSome_of_injective (ybmLStar hRND)
    (isSomeOnDistinctCo_ybmLStar hRND) (hys.comp π.injective)
  obtain ⟨p', hp', _⟩ := tildeDeltaPath_quotient_perm (ybmLStar hRND)
    (ybmBulletRel_sound_pair hRND) π (Option.some_get hr).symm
  have h1 : Option.get _ hrm = ⟨(Option.get _ hr).1, p'⟩ :=
    Option.some.inj ((Option.some_get hrm).trans hp')
  have h2 := congrArg Sigma.fst h1
  rw [ybmTildeDeltaTupleSource_def, ybmTildeDeltaTupleSource_def]
  exact h2

/-- All arrows `Ω̃_{n+1}(y_i, y_0, …, \hat{y}_i, …, y_n)` share the same source vertex
`ybmTildeDeltaTupleSource hYBM hInv hRND hys`. -/
theorem ybmTildeY_source_eq (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) (i : Fin (n + 1)) {t : Quiver.Total V}
    (ht : tildeOmega (ybmLStar hRND) (fun j ↦ ys (moveToStartFun i j)) = some t) :
    t.left = ybmTildeDeltaTupleSource hYBM hInv hRND hys := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  let zs : Fin (n + 1) → Quiver.Costar c := fun j ↦ ys (moveToStartFun i j)
  have hzs : Function.Injective zs := hys.comp (moveToStartFun_injective i)
  have htail : Function.Injective (Fin.tail zs) :=
    fun j₁ j₂ h ↦ Fin.succ_injective _ (hzs h)
  obtain ⟨⟨v, p₀⟩, hΔ₀⟩ := Option.isSome_iff_exists.mp
    (tildeDeltaPath_isSome_of_injective (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND) htail)
  obtain ⟨e, _, _, hΔ⟩ := tildeDeltaPath_eq_some_of_tildeOmega (ybmLStar hRND) hΔ₀ ht
  have hperm := tildeDeltaPath_perm_source_eq hYBM hInv hRND hys (moveToStartEquiv i)
  have hget := tildeDeltaPath_isSome_of_injective (ybmLStar hRND)
    (isSomeOnDistinctCo_ybmLStar hRND) (hys.comp (moveToStartEquiv i).injective)
  have h1 : Option.get _ hget = ⟨t.left, e.toPath.comp p₀⟩ :=
    Option.some.inj ((Option.some_get hget).trans hΔ)
  have h2 := (congrArg Sigma.fst h1).symm
  rw [← hperm, ybmTildeDeltaTupleSource_def]
  exact h2

/-- Dual co-initial arrow `ỹ_i := Ω̃_{n+1}(y_i, y_0, …, \hat{y}_i, …, y_n)` viewed in
`Quiver.Star (ybmTildeDeltaTupleSource hYBM hInv hRND hys)`. -/
noncomputable def ybmTildeY (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) (i : Fin (n + 1)) :
    Quiver.Star (ybmTildeDeltaTupleSource hYBM hInv hRND hys) :=
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  let ht := tildeOmega_isSome_of_injective (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
    (hys.comp (moveToStartFun_injective i))
  let t := Option.get _ ht
  ⟨t.right, Quiver.homOfEq t.hom
    (ybmTildeY_source_eq hYBM hInv hRND hys i (Option.some_get ht).symm) rfl⟩

theorem ybmTildeY_def (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) (i : Fin (n + 1)) :
    ybmTildeY hYBM hInv hRND hys i =
      let _ := isWeakLC_ybmLStar hYBM hInv hRND
      let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
      let ht := tildeOmega_isSome_of_injective (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
        (hys.comp (moveToStartFun_injective i))
      let t := Option.get _ ht
      ⟨t.right, Quiver.homOfEq t.hom
        (ybmTildeY_source_eq hYBM hInv hRND hys i (Option.some_get ht).symm) rfl⟩ := by rfl

private lemma total_mk_homOfEq_left {u₁ u₂ v : V} (f : u₁ ⟶ v) (h : u₁ = u₂) :
    (Quiver.Total.mk u₂ v (Quiver.homOfEq f h rfl) : Quiver.Total V) =
      Quiver.Total.mk u₁ v f := by cases h; rfl

/-- Total-arrow identification of `Ω̃_{n+1}(y_i, y_0, …, \hat{y}_i, …, y_n)` with `ỹ_i`. -/
theorem tildeOmega_moveToStart_eq_ybmTildeY (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hRND : IsRightNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) (i : Fin (n + 1)) :
    tildeOmega (ybmLStar hRND) (fun j ↦ ys (moveToStartFun i j)) =
      some (Quiver.Total.mk (ybmTildeDeltaTupleSource hYBM hInv hRND hys)
        (ybmTildeY hYBM hInv hRND hys i).1 (ybmTildeY hYBM hInv hRND hys i).2) := by
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  let ht := tildeOmega_isSome_of_injective (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND)
    (hys.comp (moveToStartFun_injective i))
  have hget := (Option.some_get ht).symm
  rw [ybmTildeY_def]
  dsimp only
  rw [total_mk_homOfEq_left]
  exact hget

/-- The dual co-initial arrows `ỹ_0, …, ỹ_n` are pairwise distinct when `σ` is non-degenerate. -/
theorem ybmTildeY_injective (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) :
    Function.Injective (ybmTildeY hYBM hInv hND.2 hys) := by
  let _ := isWeakLC_ybmLStar hYBM hInv hND.2
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hND.2
  intro i j hij
  by_contra hne
  cases n with
  | zero => exact hne ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)
  | succ m =>
    have hkne : (moveToStartEquiv i).symm j ≠ 0 := by
      intro h
      apply Ne.symm hne
      simpa [moveToStartEquiv_apply] using congrArg (moveToStartEquiv i) h
    let k : Fin (m + 1) := ((moveToStartEquiv i).symm j).pred hkne
    let τ₀ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k 0
    let p₁ : Equiv.Perm (Fin (m + 2)) := moveToStartEquiv i * extendStartPerm τ₀
    let sw0 : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.succ 0)
    let p₂ : Equiv.Perm (Fin (m + 2)) := p₁ * sw0
    have hp1_zero : p₁ 0 = i := by simp [p₁, moveToStartEquiv_apply]
    have hp1_one : p₁ (Fin.succ 0) = j := by
      change moveToStartEquiv i (extendStartPerm τ₀ (0 : Fin (m + 1)).succ) = j
      rw [extendStartPerm_succ]
      simp [τ₀, k]
    have hp2_zero : p₂ 0 = j := by
      change p₁ (sw0 0) = j
      rw [Equiv.swap_apply_left]; exact hp1_one
    have hp2_one : p₂ (Fin.succ 0) = i := by
      change p₁ (sw0 (Fin.succ 0)) = i
      rw [Equiv.swap_apply_right]; exact hp1_zero
    have hp2_tail2 (l : Fin m) : p₂ l.succ.succ = p₁ l.succ.succ := by
      change p₁ (sw0 l.succ.succ) = p₁ l.succ.succ
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero l))]
    let xs₁ : Fin m → Quiver.Costar c := fun l ↦ ys (p₁ l.succ.succ)
    let zs₁ : Fin (m + 2) → Quiver.Costar c := Fin.cons (ys i) (Fin.cons (ys j) xs₁)
    let zs₂ : Fin (m + 2) → Quiver.Costar c := Fin.cons (ys j) (Fin.cons (ys i) xs₁)
    have hzs1 : zs₁ = fun z ↦ ys (p₁ z) := funext <| Fin.cases
      (by simp [zs₁, hp1_zero])
      (Fin.cases (by dsimp only [zs₁]; rw [Fin.cons_succ, Fin.cons_zero, hp1_one])
        fun l ↦ by simp [zs₁, xs₁])
    have hzs2 : zs₂ = fun z ↦ ys (p₂ z) := funext <| Fin.cases
      (by simp [zs₂, hp2_zero])
      (Fin.cases (by dsimp only [zs₂]; rw [Fin.cons_succ, Fin.cons_zero, hp2_one])
        fun l ↦ by simp [zs₂, xs₁, hp2_tail2 l])
    have hom1 : tildeOmega (ybmLStar hND.2) zs₁ =
        tildeOmega (ybmLStar hND.2) (fun z ↦ ys (moveToStartFun i z)) := by
      rw [hzs1]
      exact tildeOmega_perm (ybmLStar hND.2) τ₀ (fun z ↦ ys (moveToStartFun i z))
    have hom2 : tildeOmega (ybmLStar hND.2) zs₂ =
        tildeOmega (ybmLStar hND.2) (fun z ↦ ys (moveToStartFun j z)) := by
      let τ₂ : Equiv.Perm (Fin (m + 2)) := (moveToStartEquiv j).symm * p₂
      have hzero2 : τ₂ 0 = 0 := by
        dsimp [τ₂]; rw [Equiv.symm_apply_eq]; simpa [moveToStartEquiv_apply] using hp2_zero
      obtain ⟨π₂, hπ₂⟩ := perm_eq_extendStartPerm_zero τ₂ hzero2
      have hzs2' : zs₂ = fun z ↦ ys (moveToStartFun j (extendStartPerm π₂ z)) := by
        rw [hzs2]; funext z; rw [hπ₂]
        change ys (p₂ z) = ys (moveToStartEquiv j (((moveToStartEquiv j).symm * p₂) z))
        simp
      rw [hzs2']
      exact tildeOmega_perm (ybmLStar hND.2) π₂ (fun z ↦ ys (moveToStartFun j z))
    have ht1 : Fin.tail zs₁ = Fin.cons (ys j) xs₁ := funext fun q ↦ by simp [zs₁]
    have hd1 : dropSecond zs₁ = Fin.cons (ys i) xs₁ := funext <| Fin.cases
      (by rw [dropSecond_zero]; simp [zs₁])
      fun l ↦ by rw [dropSecond_succ]; simp [zs₁, xs₁]
    have ht2 : Fin.tail zs₂ = Fin.cons (ys i) xs₁ := funext fun q ↦ by simp [zs₂]
    have hd2 : dropSecond zs₂ = Fin.cons (ys j) xs₁ := funext <| Fin.cases
      (by rw [dropSecond_zero]; simp [zs₂])
      fun l ↦ by rw [dropSecond_succ]; simp [zs₂, xs₁]
    have hxs1 : Function.Injective xs₁ := fun l₁ l₂ hl ↦
      Fin.succ_injective _ (Fin.succ_injective _ (p₁.injective (hys hl)))
    have hyi_nr : ys i ∉ Set.range xs₁ := by
      rintro ⟨l, hl⟩
      have heq := p₁.injective (hys (hl.trans (congrArg ys hp1_zero.symm)))
      exact Fin.succ_ne_zero _ heq
    have hyj_nr : ys j ∉ Set.range xs₁ := by
      rintro ⟨l, hl⟩
      have heq := p₁.injective (hys (hl.trans (congrArg ys hp1_one.symm)))
      exact Fin.succ_ne_zero l (Fin.succ_injective _ heq)
    obtain ⟨tx, ty, htx, hty, hright, htxy⟩ := tildeOmega_ne_of_cons (ybmLStar hND.2)
      (isSomeOnDistinctCo_ybmLStar hND.2) hxs1 hyi_nr hyj_nr (fun h ↦ hne (hys h))
    rcases tx with ⟨a₁, d, u₁⟩
    rcases ty with ⟨a₂, d₂, u₂⟩
    dsimp at hright
    subst hright
    have hs1 : (tildeOmega (ybmLStar hND.2) zs₁).isSome := by
      rw [hom1]
      exact tildeOmega_isSome_of_injective (ybmLStar hND.2) (isSomeOnDistinctCo_ybmLStar hND.2)
        (hys.comp (moveToStartFun_injective i))
    have hzeq : tildeOmega (ybmLStar hND.2) zs₁ = tildeOmega (ybmLStar hND.2) zs₂ := by
      rw [hom1, hom2, tildeOmega_moveToStart_eq_ybmTildeY, tildeOmega_moveToStart_eq_ybmTildeY, hij]
    rw [tildeOmega_succ, hd1, ht1, htx, hty] at hs1 hzeq
    rw [tildeOmega_succ, hd2, ht2, hty, htx] at hzeq
    dsimp only at hs1 hzeq
    simp only [↓reduceDIte, ybmLStar_apply, ybmBullet_apply, Option.map_some,
      Option.some.injEq] at hzeq
    obtain ⟨hfst, ha_eq, hhom⟩ := Quiver.Total.ext_iff.mp hzeq
    dsimp at hfst ha_eq hhom
    subst ha_eq
    have hr_eq : ybmBulletTotal hND.2 u₂ u₁ = ybmBulletTotal hND.2 u₁ u₂ :=
      Sigma.ext hfst hhom
    let r := ybmBulletTotal hND.2 u₁ u₂
    have hsymm1 := ybmBulletTotal_symm_lAct_total hInv hND.2 u₁ u₂
    have hsymm2 := ybmBulletTotal_symm_lAct_total hInv hND.2 u₂ u₁
    rw [hr_eq] at hsymm1 hsymm2
    obtain ⟨_, hmid, hact⟩ := Quiver.Total.ext_iff.mp (hsymm1.symm.trans hsymm2)
    have hstar : leftActEquiv hND.1 r.2 ⟨d, u₁⟩ = leftActEquiv hND.1 r.2 ⟨d, u₂⟩ :=
      Sigma.ext hmid hact
    obtain ⟨_, hu⟩ := Sigma.mk.inj ((leftActEquiv hND.1 r.2).injective hstar)
    obtain rfl := eq_of_heq hu
    exact htxy rfl

private lemma moveToStartFun_zero_self {n : ℕ} (j : Fin (n + 1)) :
    moveToStartFun (0 : Fin (n + 1)) j = j := by
  induction j using Fin.cases with
  | zero => exact moveToStartFun_zero (0 : Fin (n + 1))
  | succ l =>
    rw [moveToStartFun_succ, Fin.succAbove_zero]

private lemma tildeOmega_eq_omega_aux (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hRND : IsRightNondegenerate σ) :
    ∀ (i : ℕ) {c : V} {n : ℕ} (ys : Fin (n + 1) → Quiver.Costar c)
      (hys : Function.Injective ys) (hi : i ≤ n),
      tildeOmega (ybmLStar hRND) (fun j : Fin (n - i + 1) ↦ ys ⟨i + j.val, by omega⟩) =
        omega (ybmStar hLND)
          (prefixTuple (ybmTildeY hYBM hInv hRND hys) (i + 1) (by omega)) := by
  let _ := isWeakRC_ybmStar hYBM hInv hLND
  let _ := isWeakLC_ybmLStar hYBM hInv hRND
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hRND
  intro i
  induction i with
  | zero =>
    intro c n ys hys _
    have hsuf : (fun j : Fin (n - 0 + 1) ↦ ys ⟨0 + j.val, by omega⟩) =
        fun j ↦ ys (moveToStartFun 0 j) := funext fun j ↦ by
      simp [moveToStartFun_zero_self]
    rw [hsuf]
    change tildeOmega (ybmLStar hRND) (fun j ↦ ys (moveToStartFun 0 j)) =
      omega (ybmStar hLND) (prefixTuple (ybmTildeY hYBM hInv hRND hys) (0 + 1) (by omega))
    rw [tildeOmega_moveToStart_eq_ybmTildeY, omega_zero, prefixTuple_apply]
    rfl
  | succ k ih =>
    intro c n ys hys hi
    let xs : Fin (k + 2) → Quiver.Star (ybmTildeDeltaTupleSource hYBM hInv hRND hys) :=
      prefixTuple (ybmTildeY hYBM hInv hRND hys) (k + 2) (by omega)
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    let ys' : Fin (n + 1) → Quiver.Costar c := fun l ↦ ys (sw l)
    have hys' : Function.Injective ys' := hys.comp sw.injective
    have ih_init : omega (ybmStar hLND) (Fin.init xs) =
        tildeOmega (ybmLStar hRND) (fun j : Fin (n - k + 1) ↦ ys ⟨k + j.val, by omega⟩) := by
      have hinit : Fin.init xs =
          prefixTuple (ybmTildeY hYBM hInv hRND hys) (k + 1) (by omega) :=
        funext fun j ↦ by simp [Fin.init, xs, prefixTuple_apply]
      rw [hinit]
      exact (ih ys hys (by omega)).symm
    have hdrop : omega (ybmStar hLND) (dropPenult xs) =
        tildeOmega (ybmLStar hRND) (fun j : Fin (n - k + 1) ↦ ys' ⟨k + j.val, by omega⟩) := by
      rw [ih ys' hys' (by omega)]
      refine omega_eq_of_total_eq (ybmStar hLND)
        (tildeDeltaPath_perm_source_eq hYBM hInv hRND hys sw).symm fun j ↦ ?_
      have h1 : some (Quiver.Total.mk (ybmTildeDeltaTupleSource hYBM hInv hRND hys)
            (dropPenult xs j).1 (dropPenult xs j).2 : Quiver.Total V) =
          some (Quiver.Total.mk (ybmTildeDeltaTupleSource hYBM hInv hRND hys')
            (prefixTuple (ybmTildeY hYBM hInv hRND hys') (k + 1) (by omega) j).1
            (prefixTuple (ybmTildeY hYBM hInv hRND hys') (k + 1) (by omega) j).2) := by
        rw [prefixTuple_apply, ← tildeOmega_moveToStart_eq_ybmTildeY]
        rw [show (fun z ↦ ys' (moveToStartFun (Fin.castLE (by omega) j) z)) =
            fun z ↦ ys (sw (moveToStartFun (Fin.castLE (by omega) j) z)) from rfl]
        rw [tildeOmega_comp_perm_moveToStart]
        cases j using Fin.lastCases with
        | last =>
          rw [dropPenult_last]
          dsimp only [xs]
          rw [prefixTuple_apply]
          change some (Quiver.Total.mk _ (ybmTildeY hYBM hInv hRND hys ⟨k + 1, by omega⟩).1
            (ybmTildeY hYBM hInv hRND hys ⟨k + 1, by omega⟩).2) = _
          rw [← tildeOmega_moveToStart_eq_ybmTildeY]
          have hcast_last : (Fin.castLE (by omega) (Fin.last k) : Fin (n + 1)) =
              ⟨k, by omega⟩ := Fin.ext rfl
          have hsw : sw (Fin.castLE (by omega) (Fin.last k)) = ⟨k + 1, by omega⟩ := by
            rw [hcast_last, Equiv.swap_apply_left]
          rw [hsw]
        | cast l =>
          rw [dropPenult_castSucc]
          dsimp only [xs]
          rw [prefixTuple_apply]
          change some (Quiver.Total.mk _ (ybmTildeY hYBM hInv hRND hys ⟨l.val, by omega⟩).1
            (ybmTildeY hYBM hInv hRND hys ⟨l.val, by omega⟩).2) = _
          rw [← tildeOmega_moveToStart_eq_ybmTildeY]
          have hne1 : Fin.castLE (by omega) l.castSucc ≠ (⟨k, by omega⟩ : Fin (n + 1)) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : Fin.castLE (by omega) l.castSucc ≠ (⟨k + 1, by omega⟩ : Fin (n + 1)) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hsw : sw (Fin.castLE (by omega) l.castSucc) = ⟨l.val, by omega⟩ := by
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; rfl
          rw [hsw]
      exact Option.some.inj h1
    let T : Fin (n - (k + 1) + 1) → Quiver.Costar c :=
      fun j ↦ ys ⟨(k + 1) + j.val, by omega⟩
    let T' : Fin (n - (k + 1) + 1) → Quiver.Costar c :=
      fun j ↦ ys' ⟨(k + 1) + j.val, by omega⟩
    have hT_inj : Function.Injective T := fun p q h ↦
      Fin.ext (by have := congrArg Fin.val (hys h); dsimp at this; omega)
    have hT'_inj : Function.Injective T' := fun p q h ↦
      Fin.ext (by have := congrArg Fin.val (hys' h); dsimp at this; omega)
    obtain ⟨⟨a₀, c₀, s⟩, hs⟩ := Option.isSome_iff_exists.mp
      (tildeOmega_isSome_of_injective (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND) hT_inj)
    obtain ⟨⟨a₁, c₁, s'⟩, hs'⟩ := Option.isSome_iff_exists.mp
      (tildeOmega_isSome_of_injective (ybmLStar hRND) (isSomeOnDistinctCo_ybmLStar hRND) hT'_inj)
    have htail_eq : Fin.tail T = Fin.tail T' := funext fun l ↦ by
      have hne1 : (⟨(k + 1) + l.succ.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ :=
        fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      have hne2 : (⟨(k + 1) + l.succ.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ :=
        fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      change ys ⟨(k + 1) + l.succ.val, by omega⟩ = ys (sw ⟨(k + 1) + l.succ.val, by omega⟩)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hc_eq : c₀ = c₁ := tildeOmega_right_eq_of_tail (ybmLStar hRND) htail_eq hs hs'
    subst hc_eq
    have hcast : n - k + 1 = (n - (k + 1)) + 2 := by omega
    let S : Fin ((n - (k + 1)) + 2) → Quiver.Costar c :=
      fun j ↦ ys ⟨k + j.val, by omega⟩
    let S' : Fin ((n - (k + 1)) + 2) → Quiver.Costar c :=
      fun j ↦ ys' ⟨k + j.val, by omega⟩
    have hS_eq : tildeOmega (ybmLStar hRND) (fun j : Fin (n - k + 1) ↦ ys ⟨k + j.val, by omega⟩) =
        tildeOmega (ybmLStar hRND) S := by
      have aux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f₁ : Fin (m₁ + 1) → Quiver.Costar c)
          (f₂ : Fin (m₂ + 1) → Quiver.Costar c),
          (∀ j : Fin (m₁ + 1), f₁ j = f₂ (Fin.cast (by omega) j)) →
          tildeOmega (ybmLStar hRND) f₁ = tildeOmega (ybmLStar hRND) f₂ := by
        rintro _ _ rfl f₁ f₂ hf; congr 1; exact funext hf
      exact aux (by omega) _ _ fun j ↦ rfl
    have hS'_eq : tildeOmega (ybmLStar hRND)
          (fun j : Fin (n - k + 1) ↦ ys' ⟨k + j.val, by omega⟩) =
        tildeOmega (ybmLStar hRND) S' := by
      have aux : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f₁ : Fin (m₁ + 1) → Quiver.Costar c)
          (f₂ : Fin (m₂ + 1) → Quiver.Costar c),
          (∀ j : Fin (m₁ + 1), f₁ j = f₂ (Fin.cast (by omega) j)) →
          tildeOmega (ybmLStar hRND) f₁ = tildeOmega (ybmLStar hRND) f₂ := by
        rintro _ _ rfl f₁ f₂ hf; congr 1; exact funext hf
      exact aux (by omega) _ _ fun j ↦ rfl
    have ht_S : Fin.tail S = T := funext fun l ↦
      congrArg ys (Fin.ext (by simp; omega))
    have hd_S : dropSecond S = T' := funext <| Fin.cases
      (by
        rw [dropSecond_zero]
        change ys ⟨k + 0, by omega⟩ = ys (sw ⟨(k + 1) + 0, by omega⟩)
        have hsw : sw ⟨(k + 1) + 0, by omega⟩ = ⟨k + 0, by omega⟩ := by simp [sw]
        rw [hsw])
      fun l ↦ by
        rw [dropSecond_succ]
        have hne1 : (⟨(k + 1) + l.succ.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        have hne2 : (⟨(k + 1) + l.succ.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        change ys ⟨k + l.succ.succ.val, by omega⟩ = ys (sw ⟨(k + 1) + l.succ.val, by omega⟩)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact congrArg ys (Fin.ext (by simp; omega))
    have ht_S' : Fin.tail S' = T' := funext fun l ↦
      congrArg ys' (Fin.ext (by simp; omega))
    have hd_S' : dropSecond S' = T := funext <| Fin.cases
      (by
        rw [dropSecond_zero]
        change ys (sw ⟨k + 0, by omega⟩) = ys ⟨(k + 1) + 0, by omega⟩
        have hsw : sw ⟨k + 0, by omega⟩ = ⟨(k + 1) + 0, by omega⟩ := by simp [sw]
        rw [hsw])
      fun l ↦ by
        rw [dropSecond_succ]
        have hne1 : (⟨k + l.succ.succ.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        have hne2 : (⟨k + l.succ.succ.val, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        change ys (sw ⟨k + l.succ.succ.val, by omega⟩) = ys ⟨(k + 1) + l.succ.val, by omega⟩
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact congrArg ys (Fin.ext (by simp; omega))
    rcases hxy : ybmBulletTotal hRND s' s with ⟨w, xy⟩
    rcases hyx : ybmBulletTotal hRND s s' with ⟨w', yx⟩
    have hw : w = w' := by
      have h := ybmBulletTotal_source_eq hInv hRND s' s
      rwa [hxy, hyx] at h
    subst hw
    have hom_S : tildeOmega (ybmLStar hRND) S = some (Quiver.Total.mk w a₀ yx) := by
      rw [tildeOmega_succ, hd_S, ht_S, hs', hs]
      simp [ybmLStar_apply, ybmBullet_apply, hyx]
    have hom_S' : tildeOmega (ybmLStar hRND) S' = some (Quiver.Total.mk w a₁ xy) := by
      rw [tildeOmega_succ, hd_S', ht_S', hs, hs']
      simp [ybmLStar_apply, ybmBullet_apply, hxy]
    have hcompat : ybmStar hLND yx xy = some (Quiver.Star.mk s) :=
      (isWeakRLC_ybmStar_ybmLStar hYBM hInv ⟨hLND, hRND⟩).lc_rc_compat
        (by rw [ybmLStar_apply, ybmBullet_apply, hxy])
        (by rw [ybmLStar_apply, ybmBullet_apply, hyx])
    change tildeOmega (ybmLStar hRND) T = omega (ybmStar hLND) xs
    rw [hs, omega_succ, ih_init, hdrop, hS_eq, hS'_eq, hom_S, hom_S']
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true rfl), hcompat]
    rfl

/-- Dual compatibility identity `\label{eqn:tildeomega}`: for an injective tuple
`ys : Fin (n + 1) → Costar c` and `i : Fin (n + 1)`,
`Ω̃_{n+1-i}(y_i, …, y_n) = Ω_{i+1}(ỹ_0, …, ỹ_i)`. -/
theorem tildeOmega_eq_omega_ybm (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) (i : Fin (n + 1)) :
    tildeOmega (ybmLStar hND.2) (fun j : Fin (n - i.val + 1) ↦ ys ⟨i.val + j.val, by omega⟩) =
      omega (ybmStar hND.1)
        (prefixTuple (ybmTildeY hYBM hInv hND.2 hys) (i.val + 1) (by omega)) :=
  tildeOmega_eq_omega_aux hYBM hInv hND.1 hND.2 i.val ys hys (by omega)

/-- Prefix-suffix path factorization of `Δ̃_{n+1}(ys)`: for every `m ≤ n + 1`, the path
`Δ̃_{n+1}(ys)` factors as the composition of `Δ_m(ỹ_0, …, ỹ_{m-1})` followed by
`Δ̃_{n+1-m}(y_m, …, y_n)`. -/
theorem tildeDeltaPath_split_deltaPath_ybm (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) (m : ℕ) (hm : m ≤ n + 1) :
    let _ := isWeakRC_ybmStar hYBM hInv hND.1
    let _ := isWeakLC_ybmLStar hYBM hInv hND.2
    let src := ybmTildeDeltaTupleSource hYBM hInv hND.2 hys
    ∃ (u : V) (p₀ : Quiver.Path src u) (q₀ : Quiver.Path u c) (p : Quiver.Path src c),
      tildeDeltaPath (ybmLStar hND.2) ys = some ⟨src, p⟩ ∧
      deltaPath (ybmStar hND.1) (prefixTuple (ybmTildeY hYBM hInv hND.2 hys) m hm) =
        some ⟨u, p₀⟩ ∧
      tildeDeltaPath (ybmLStar hND.2) (suffixTuple ys m hm) = some ⟨u, q₀⟩ ∧
      p₀.comp q₀ = p := by
  let _ := isWeakRC_ybmStar hYBM hInv hND.1
  let _ := isWeakLC_ybmLStar hYBM hInv hND.2
  let _ := isLeftInjectiveWeakCoRC_ybmLStar hND.2
  let src := ybmTildeDeltaTupleSource hYBM hInv hND.2 hys
  let hr := tildeDeltaPath_isSome_of_injective (ybmLStar hND.2)
    (isSomeOnDistinctCo_ybmLStar hND.2) hys
  let p : Quiver.Path src c := (Option.get _ hr).2
  have hp : tildeDeltaPath (ybmLStar hND.2) ys = some ⟨src, p⟩ := (Option.some_get hr).symm
  induction m with
  | zero =>
    refine ⟨src, .nil, p, p, hp, deltaPath_zero (ybmStar hND.1) src _, ?_, Quiver.Path.nil_comp p⟩
    have hsuf : suffixTuple ys 0 (Nat.zero_le _) = ys := funext fun j ↦ by simp [suffixTuple_apply]
    rw [hsuf]; exact hp
  | succ k ih =>
    obtain ⟨u, p₀, q₀, p', hp', hΔ₀, hΔt₀, hcomp₀⟩ := ih (by omega)
    have hp_eq : p' = p := eq_of_heq (Sigma.mk.inj (Option.some.inj (hp'.symm.trans hp))).2
    subst hp_eq
    have hcast : n + 1 - k = (n - k) + 1 := by omega
    let suf : Fin ((n - k) + 1) → Quiver.Costar c := fun j ↦ ys ⟨k + j.val, by omega⟩
    have hsuf_eq : tildeDeltaPath (ybmLStar hND.2) suf = some ⟨u, q₀⟩ := by
      have h1 : suf = fun j ↦ suffixTuple ys k (by omega) (Fin.cast hcast.symm j) :=
        funext fun j ↦ by simp [suf, suffixTuple_apply]
      rw [h1, tildeDeltaPath_cast (ybmLStar hND.2) hcast (suffixTuple ys k (by omega))]
      exact hΔt₀
    obtain ⟨v, q₁, e, hΔt₁, hps, rfl⟩ := tildeDeltaPath_succ_some_inv (ybmLStar hND.2) hsuf_eq
    have hcast2 : n - k = n + 1 - (k + 1) := by omega
    have htail_suf : (fun j : Fin (n + 1 - (k + 1)) ↦
        (Fin.tail suf) (Fin.cast hcast2.symm j)) = suffixTuple ys (k + 1) hm := by
      funext j
      simp only [Fin.tail, suf, suffixTuple_apply, Fin.val_cast, Fin.val_succ]
      congr 1; apply Fin.ext; dsimp; omega
    have hom_tilde : tildeOmega (ybmLStar hND.2) suf = some (Quiver.Total.mk u v e) :=
      (tildeOmega_eq_of_tildeDeltaPath_tail (ybmLStar hND.2) hΔt₁ e).mpr hps
    have hom_rc : omega (ybmStar hND.1)
        (prefixTuple (ybmTildeY hYBM hInv hND.2 hys) (k + 1) hm) =
        some (Quiver.Total.mk u v e) := by
      rw [← tildeOmega_eq_omega_aux hYBM hInv hND.1 hND.2 k ys hys (by omega)]
      exact hom_tilde
    have hinit_pref : Fin.init (prefixTuple (ybmTildeY hYBM hInv hND.2 hys) (k + 1) hm) =
        prefixTuple (ybmTildeY hYBM hInv hND.2 hys) k (by omega) :=
      funext fun j ↦ by simp [Fin.init, prefixTuple_apply]
    obtain ⟨e', he', _, hΔ₁⟩ := deltaPath_eq_some_of_omega (ybmStar hND.1)
      (by rw [hinit_pref]; exact hΔ₀) hom_rc
    obtain ⟨hu', hv', hee'⟩ := Quiver.Total.ext_iff.mp he'
    dsimp at hu' hv' hee'
    have he_eq : e = e' := eq_of_heq hee'
    subst he_eq
    rw [← tildeDeltaPath_cast (ybmLStar hND.2) hcast2 (Fin.tail suf), htail_suf] at hΔt₁
    exact ⟨v, p₀.comp e.toPath, q₁, p, hp, hΔ₁, hΔt₁,
      (Quiver.Path.comp_assoc p₀ e.toPath q₁).trans hcomp₀⟩

/-- Path-level identification `Δ̃_{n+1}(ys) = Δ_{n+1}(ỹ)` for injective tuples
`ys : Fin (n + 1) → Costar c`. -/
theorem tildeDeltaPath_eq_deltaPath_ybm (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {c : V} {n : ℕ} {ys : Fin (n + 1) → Quiver.Costar c}
    (hys : Function.Injective ys) :
    let _ := isWeakRC_ybmStar hYBM hInv hND.1
    let _ := isWeakLC_ybmLStar hYBM hInv hND.2
    ∃ p : Quiver.Path (ybmTildeDeltaTupleSource hYBM hInv hND.2 hys) c,
      tildeDeltaPath (ybmLStar hND.2) ys =
        some ⟨ybmTildeDeltaTupleSource hYBM hInv hND.2 hys, p⟩ ∧
      deltaPath (ybmStar hND.1) (ybmTildeY hYBM hInv hND.2 hys) = some ⟨c, p⟩ := by
  let _ := isWeakRC_ybmStar hYBM hInv hND.1
  let _ := isWeakLC_ybmLStar hYBM hInv hND.2
  obtain ⟨u, p₀, q₀, p, hp, hΔ₀, hΔt₀, hcomp⟩ :=
    tildeDeltaPath_split_deltaPath_ybm hYBM hInv hND hys (n + 1) le_rfl
  have hzero_len : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
  have hzero : tildeDeltaPath (ybmLStar hND.2) (suffixTuple ys (n + 1) le_rfl) =
      some ⟨c, .nil⟩ := by
    rw [← tildeDeltaPath_cast (ybmLStar hND.2) hzero_len (suffixTuple ys (n + 1) le_rfl)]
    exact tildeDeltaPath_zero (ybmLStar hND.2) c _
  obtain ⟨rfl, hq₀⟩ := Sigma.mk.inj (Option.some.inj (hzero.symm.trans hΔt₀))
  obtain rfl : q₀ = .nil := (eq_of_heq hq₀).symm
  have hp₀ : p₀ = p := by simpa using hcomp
  subst hp₀
  have hpref : prefixTuple (ybmTildeY hYBM hInv hND.2 hys) (n + 1) le_rfl =
      ybmTildeY hYBM hInv hND.2 hys := funext fun j ↦ by simp [prefixTuple_apply]
  rw [hpref] at hΔ₀
  exact ⟨p₀, hp, hΔ₀⟩

/-- Identification `Δ̃_J = Δ_{J̃}` in `Quiver.Total (StructCat σ)` for any nonempty finite set `J`
enumerated injectively by `ys : Fin (n + 1) → Costar c`. -/
theorem ybmTildeDelta_eq_ybmDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {c : V} {n : ℕ} {J : Finset (Quiver.Costar c)}
    {ys : Fin (n + 1) → Quiver.Costar c} (hys : Function.Injective ys)
    (himg : ∀ z, z ∈ J ↔ z ∈ Set.range ys)
    [DecidableEq (Quiver.Star (ybmTildeDeltaTupleSource hYBM hInv hND.2 hys))] :
    let src := ybmTildeDeltaTupleSource hYBM hInv hND.2 hys
    let I := Finset.univ.image (ybmTildeY hYBM hInv hND.2 hys)
    ybmTildeDeltaSource hYBM hInv hND.2 J = src ∧
    ybmDeltaTarget hYBM hInv hND.1 I = c ∧
    (Quiver.Total.mk (ybmTildeDelta hYBM hInv hND.2 J).1 ((StructCat.of σ).obj c)
        (ybmTildeDelta hYBM hInv hND.2 J).2 : Quiver.Total (StructCat σ)) =
      Quiver.Total.mk ((StructCat.of σ).obj src) (ybmDelta hYBM hInv hND.1 I).1
        (ybmDelta hYBM hInv hND.1 I).2 := by
  let _ := isWeakRC_ybmStar hYBM hInv hND.1
  let _ := isWeakLC_ybmLStar hYBM hInv hND.2
  let src := ybmTildeDeltaTupleSource hYBM hInv hND.2 hys
  let I := Finset.univ.image (ybmTildeY hYBM hInv hND.2 hys)
  obtain ⟨p, hp_tilde, hp⟩ := tildeDeltaPath_eq_deltaPath_ybm hYBM hInv hND hys
  obtain ⟨hsrc, htdel⟩ := ybmTildeDelta_eq_of_injective hYBM hInv hND.2 hys himg hp_tilde
  have himgI : ∀ z : Quiver.Star src,
      z ∈ I ↔ z ∈ Set.range (ybmTildeY hYBM hInv hND.2 hys) := fun z ↦ by simp [I]
  obtain ⟨htgt, hdel⟩ := ybmDelta_eq_of_injective hYBM hInv hND.1
    (ybmTildeY_injective hYBM hInv hND hys) himgI hp
  refine ⟨hsrc, htgt, ?_⟩
  rw [htdel, hdel]
  rfl

private lemma ybmGarsideFamily_of_total_eq {X₁ X₂ Y₁ Y₂ : StructCat σ} {f₁ : X₁ ⟶ Y₁}
    {f₂ : X₂ ⟶ Y₂}
    (htot : (Quiver.Total.mk X₁ Y₁ f₁ : Quiver.Total (StructCat σ)) = Quiver.Total.mk X₂ Y₂ f₂)
    (hf₂ : ybmGarsideFamily σ f₂) : ybmGarsideFamily σ f₁ := by
  obtain ⟨hX, hY, hf⟩ := Quiver.Total.ext_iff.mp htot
  dsimp at hX hY hf
  subst hX hY
  obtain rfl : f₁ = f₂ := eq_of_heq hf
  exact hf₂

private lemma ybmGarsideFamily_of_costar_eq {X₁ X₂ Y : StructCat σ} {f₁ : X₁ ⟶ Y} {f₂ : X₂ ⟶ Y}
    (h : Quiver.Costar.mk f₁ = Quiver.Costar.mk f₂) (hf₂ : ybmGarsideFamily σ f₂) :
    ybmGarsideFamily σ f₁ := by
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hf
  exact hf₂

/-- Every finite-set left-LCM `Δ̃_J` belongs to the Garside family `ybmGarsideFamily σ`. -/
theorem ybmGarsideFamily_ybmTildeDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {c : V} (J : Finset (Quiver.Costar c)) :
    ybmGarsideFamily σ (ybmTildeDelta hYBM hInv hND.2 J).2 := by
  classical
  rcases hcard : J.card with _ | n
  · obtain rfl : J = ∅ := Finset.card_eq_zero.mp hcard
    refine ybmGarsideFamily_of_costar_eq (ybmTildeDelta_empty hYBM hInv hND.2 c) ?_
    rw [ybmGarsideFamily_def]
    exact rightLcmClosure_id (ybmAtoms σ) ((StructCat.of σ).obj c)
  · let ys : Fin (n + 1) → Quiver.Costar c :=
      fun i ↦ ((Finset.equivFin J).symm (Fin.cast hcard.symm i)).1
    have hys : Function.Injective ys :=
      (equivFin_inj J).comp (Fin.cast_injective hcard.symm)
    have himg : ∀ z : Quiver.Costar c, z ∈ J ↔ z ∈ Set.range ys := fun z ↦ by
      constructor
      · intro hz
        refine ⟨Fin.cast hcard (Finset.equivFin J ⟨z, hz⟩), ?_⟩
        simp [ys]
      · rintro ⟨i, rfl⟩
        exact ((Finset.equivFin J).symm (Fin.cast hcard.symm i)).2
    obtain ⟨_, _, htot⟩ := ybmTildeDelta_eq_ybmDelta hYBM hInv hND hys himg
    let I := Finset.univ.image (ybmTildeY hYBM hInv hND.2 hys)
    have hmem : ybmGarsideFamily σ (ybmDelta hYBM hInv hND.1 I).2 :=
      (ybmGarsideFamily_iff_exists_finset hYBM hInv hND.1 _).mpr ⟨I, rfl⟩
    exact ybmGarsideFamily_of_total_eq htot hmem

end DualTildeOmegaAndDelta

/-! ### Section 2: Proposition `\label{prop:Deltas1}` -/

section PropDeltas1

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- Explicit co-terminal description of `ybmGarsideFamily σ` as `{Δ̃_J}` over all finite subsets
`J ⊆ Quiver.Costar Y.as` (including `J = ∅` for identities). -/
theorem ybmGarsideFamily_iff_exists_costar_finset (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hND : IsNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    ybmGarsideFamily σ f ↔
      ∃ J : Finset (@Quiver.Costar V Q Y.as),
        Quiver.Costar.mk f = ybmTildeDelta hYBM hInv hND.2 J := by
  classical
  constructor
  · intro hf
    obtain ⟨I, hI⟩ := (ybmGarsideFamily_iff_exists_finset hYBM hInv hND.1 f).mp hf
    rcases hcard : I.card with _ | n
    · obtain rfl : I = ∅ := Finset.card_eq_zero.mp hcard
      rw [ybmDelta_empty hYBM hInv hND.1 (X.as : V)] at hI
      obtain ⟨rfl, hf_eq⟩ := Sigma.mk.inj hI
      obtain rfl : f = 𝟙 X := eq_of_heq hf_eq
      exact ⟨∅, (ybmTildeDelta_empty hYBM hInv hND.2 (X.as : V)).symm⟩
    · let xs : Fin (n + 1) → @Quiver.Star V Q X.as :=
        fun i ↦ ((Finset.equivFin I).symm (Fin.cast hcard.symm i)).1
      have hxs : Function.Injective xs :=
        (equivFin_inj I).comp (Fin.cast_injective hcard.symm)
      have himg : ∀ z : @Quiver.Star V Q X.as, z ∈ I ↔ z ∈ Set.range xs := fun z ↦ by
        constructor
        · intro hz
          refine ⟨Fin.cast hcard (Finset.equivFin I ⟨z, hz⟩), ?_⟩
          simp [xs]
        · rintro ⟨i, rfl⟩
          exact ((Finset.equivFin I).symm (Fin.cast hcard.symm i)).2
      obtain ⟨_, _, htot⟩ := ybmDelta_eq_ybmTildeDelta hYBM hInv hND hxs himg
      let tgt := ybmDeltaTupleTarget hYBM hInv hND.1 hxs
      let J₀ : Finset (Quiver.Costar tgt) := Finset.univ.image (ybmTildeX hYBM hInv hND.1 hxs)
      have htot_f : (Quiver.Total.mk X Y f : Quiver.Total (StructCat σ)) =
          Quiver.Total.mk (ybmTildeDelta hYBM hInv hND.2 J₀).1 ((StructCat.of σ).obj tgt)
            (ybmTildeDelta hYBM hInv hND.2 J₀).2 := by
        have hf_del : (Quiver.Total.mk X Y f : Quiver.Total (StructCat σ)) =
            Quiver.Total.mk X (ybmDelta hYBM hInv hND.1 I).1 (ybmDelta hYBM hInv hND.1 I).2 := by
          obtain ⟨hY, hf'⟩ := Sigma.mk.inj hI
          exact Quiver.Total.ext rfl hY hf'
        exact hf_del.trans htot
      obtain ⟨hX, hY_eq, hhom⟩ := Quiver.Total.ext_iff.mp htot_f
      dsimp at hX hY_eq hhom
      have hcast : ∀ {Y₁ Y₂ : StructCat σ} (hY : Y₁ = Y₂) (g : X ⟶ Y₁)
          (J : Finset (@Quiver.Costar V Q Y₂.as)),
          (X = (ybmTildeDelta hYBM hInv hND.2 J).1) →
          g ≍ (ybmTildeDelta hYBM hInv hND.2 J).2 →
          ∃ J' : Finset (@Quiver.Costar V Q Y₁.as),
            Quiver.Costar.mk g = ybmTildeDelta hYBM hInv hND.2 J' := by
        rintro _ _ rfl _ J hX' hhom'
        exact ⟨J, Sigma.ext hX' hhom'⟩
      exact hcast hY_eq f J₀ hX hhom
  · rintro ⟨J, hJ⟩
    exact ybmGarsideFamily_of_costar_eq hJ (ybmGarsideFamily_ybmTildeDelta hYBM hInv hND J)

/-- Proposition `\label{prop:Deltas1}`: `ybmGarsideFamily σ` is the union of
`{Δ̃_J | 1 ≤ |J| < +∞}` and all identities. -/
theorem ybmGarsideFamily_iff_tildeDelta (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hND : IsNondegenerate σ) {X Y : StructCat σ} (f : X ⟶ Y) :
    ybmGarsideFamily σ f ↔ Quiver.Costar.mk f = Quiver.Costar.mk (𝟙 Y) ∨
      ∃ J : Finset (@Quiver.Costar V Q Y.as),
        J.Nonempty ∧ Quiver.Costar.mk f = ybmTildeDelta hYBM hInv hND.2 J := by
  rw [ybmGarsideFamily_iff_exists_costar_finset hYBM hInv hND f]
  constructor
  · rintro ⟨J, hJ⟩
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (hJ.trans (ybmTildeDelta_empty hYBM hInv hND.2 (Y.as : V)))
    · exact Or.inr ⟨J, hne, hJ⟩
  · rintro (hid | ⟨J, _, hJ⟩)
    · exact ⟨∅, hid.trans (ybmTildeDelta_empty hYBM hInv hND.2 (Y.as : V)).symm⟩
    · exact ⟨J, hJ⟩

end PropDeltas1

/-! ### Section 3: Perfection of the Garside Family `E` -/

section Perfection

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

private lemma isLeftLcm_of_costar_eq {X₁ X₂ X₁' X₂' W Z : StructCat σ}
    {f : X₁ ⟶ Z} {g : X₂ ⟶ Z} {f' : X₁' ⟶ Z} {g' : X₂' ⟶ Z} {m : W ⟶ Z}
    (hf : Quiver.Costar.mk f = Quiver.Costar.mk f')
    (hg : Quiver.Costar.mk g = Quiver.Costar.mk g')
    (hm : IsLeftLcm f g m) : IsLeftLcm f' g' m := by
  obtain ⟨rfl, hf'⟩ := Sigma.mk.inj hf; obtain rfl := eq_of_heq hf'
  obtain ⟨rfl, hg'⟩ := Sigma.mk.inj hg; obtain rfl := eq_of_heq hg'
  exact hm

/-- Unlabelled Corollary (Section 5.4): for an involutive non-degenerate quiver-theoretic
Yang--Baxter map `σ`, the minimal Garside family `ybmGarsideFamily σ` is perfect. -/
theorem isPerfectGarsideFamily_ybmGarsideFamily (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hND : IsNondegenerate σ) :
    IsPerfectGarsideFamily (ybmGarsideFamily σ) := by
  classical
  let _ := isWeakRC_ybmStar hYBM hInv hND.1
  let _ := isWeakLC_ybmLStar hYBM hInv hND.2
  let _ := isLeftOre_structCat hYBM hInv hND
  let _ := hasLeftLcms_structCat hYBM hInv hND.2
  let _ := hasNoNontrivialIso_structCat hYBM hInv hND.1
  let _ := isRightCancellative_structCat hYBM hInv hND.2
  refine isPerfectGarsideFamily_of_leftCompl
    (isGarsideFamily_ybmGarsideFamily hYBM hInv hND.1) ?_
  intro Y W Z X s t h hs ht hcompl
  obtain ⟨I, hI⟩ := (ybmGarsideFamily_iff_exists_costar_finset hYBM hInv hND s).mp hs
  obtain ⟨J, hJ⟩ := (ybmGarsideFamily_iff_exists_costar_finset hYBM hInv hND t).mp ht
  have hlcm_union : IsLeftLcm s t (ybmTildeDelta hYBM hInv hND.2 (I ∪ J)).2 :=
    isLeftLcm_of_costar_eq hI.symm hJ.symm (isLeftLcm_ybmTildeDelta_union hYBM hInv hND.2 I J)
  have hlcm_ht : IsLeftLcm s t (h ≫ t) := ((isLeftCompl_iff t s h).mp hcompl).symm
  have hht_eq : Quiver.Costar.mk (h ≫ t) = ybmTildeDelta hYBM hInv hND.2 (I ∪ J) :=
    rightDiv_antisymm (hlcm_ht.2 _ hlcm_union.1) (hlcm_union.2 _ hlcm_ht.1)
  have hmem_ht : ybmGarsideFamily σ (h ≫ t) :=
    ybmGarsideFamily_of_costar_eq hht_eq (ybmGarsideFamily_ybmTildeDelta hYBM hInv hND (I ∪ J))
  refine ⟨le_sharp _ _ ?_, le_sharp _ _ hmem_ht⟩
  let D : Finset (@Quiver.Costar V Q Z.as) := I \ J
  rcases hD : D.card with _ | m₀
  · have hDemp : D = ∅ := Finset.card_eq_zero.mp hD
    have hIJ : I ∪ J = J := Finset.union_eq_right.mpr (Finset.sdiff_eq_empty_iff_subset.mp hDemp)
    rw [hIJ, ← hJ] at hht_eq
    obtain ⟨rfl, hht'⟩ := Sigma.mk.inj hht_eq
    have hheq : h ≫ t = 𝟙 X ≫ t := (eq_of_heq hht').trans (Category.id_comp t).symm
    rw [IsRightCancellative.cancel_right t hheq, ybmGarsideFamily_def]
    exact rightLcmClosure_id (ybmAtoms σ) X
  · let m := m₀ + 1
    let r := J.card
    let n := m₀ + r
    let ys : Fin (n + 1) → @Quiver.Costar V Q Z.as := fun i ↦
      if hi : i.val < m then ((Finset.equivFin D).symm (Fin.cast hD.symm ⟨i.val, hi⟩)).1
      else ((Finset.equivFin J).symm ⟨i.val - m, by omega⟩).1
    have hdisj : Disjoint D J := Finset.sdiff_disjoint
    have hys_inj : Function.Injective ys := by
      intro i j hij
      dsimp only [ys] at hij
      split_ifs at hij with hi hj hj
      · have h1 : Fin.cast hD.symm ⟨i.val, hi⟩ = Fin.cast hD.symm ⟨j.val, hj⟩ :=
          (Finset.equivFin D).symm.injective (Subtype.ext hij)
        exact Fin.ext (Fin.mk.inj (Fin.cast_injective hD.symm h1))
      · exfalso
        exact Finset.disjoint_left.mp hdisj
          ((Finset.equivFin D).symm (Fin.cast hD.symm ⟨i.val, hi⟩)).2
          (hij ▸ ((Finset.equivFin J).symm ⟨j.val - m, by omega⟩).2)
      · exfalso
        exact Finset.disjoint_left.mp hdisj
          ((Finset.equivFin D).symm (Fin.cast hD.symm ⟨j.val, hj⟩)).2
          (hij.symm ▸ ((Finset.equivFin J).symm ⟨i.val - m, by omega⟩).2)
      · have h1 : (⟨i.val - m, by omega⟩ : Fin J.card) = ⟨j.val - m, by omega⟩ :=
          (Finset.equivFin J).symm.injective (Subtype.ext hij)
        have hval := Fin.mk.inj h1
        exact Fin.ext (by omega)
    have himg_union : ∀ z : @Quiver.Costar V Q Z.as, z ∈ I ∪ J ↔ z ∈ Set.range ys := by
      intro z
      constructor
      · intro hz
        by_cases hzJ : z ∈ J
        · let idx := Finset.equivFin J ⟨z, hzJ⟩
          refine ⟨⟨m + idx.val, by omega⟩, ?_⟩
          have hnot : ¬ (m + idx.val < m) := by omega
          simp only [ys, hnot, ↓reduceDIte]
          have hsub : (⟨m + idx.val - m, by omega⟩ : Fin J.card) = idx :=
            Fin.ext (by dsimp; omega)
          rw [hsub]
          exact congrArg Subtype.val ((Finset.equivFin J).symm_apply_apply ⟨z, hzJ⟩)
        · have hzD : z ∈ D := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_union.mp hz).resolve_right hzJ, hzJ⟩
          let idx := Finset.equivFin D ⟨z, hzD⟩
          have hlt : idx.val < m := by omega
          refine ⟨⟨idx.val, by omega⟩, ?_⟩
          simp only [ys, hlt, ↓reduceDIte]
          have h1 : Fin.cast hD.symm ⟨idx.val, hlt⟩ = idx := Fin.ext rfl
          rw [h1]
          exact congrArg Subtype.val ((Finset.equivFin D).symm_apply_apply ⟨z, hzD⟩)
      · rintro ⟨i, rfl⟩
        dsimp only [ys]
        split_ifs with hi
        · exact Finset.mem_union_left J
            (Finset.mem_sdiff.mp
              ((Finset.equivFin D).symm (Fin.cast hD.symm ⟨i.val, hi⟩)).2).1
        · exact Finset.mem_union_right I ((Finset.equivFin J).symm ⟨i.val - m, by omega⟩).2
    have hsuf_inj : Function.Injective (suffixTuple ys m (by omega)) := fun i j hij ↦ by
      rw [suffixTuple_apply, suffixTuple_apply] at hij
      have hval := congrArg Fin.val (hys_inj hij)
      dsimp at hval
      exact Fin.ext (by omega)
    have himg_J : ∀ z : @Quiver.Costar V Q Z.as,
        z ∈ J ↔ z ∈ Set.range (suffixTuple ys m (by omega)) := by
      intro z
      constructor
      · intro hzJ
        let idx := Finset.equivFin J ⟨z, hzJ⟩
        refine ⟨⟨idx.val, by omega⟩, ?_⟩
        have hnot : ¬ (m + idx.val < m) := by omega
        simp only [suffixTuple_apply, ys, hnot, ↓reduceDIte]
        have hsub : (⟨m + idx.val - m, by omega⟩ : Fin J.card) = idx :=
          Fin.ext (by dsimp; omega)
        rw [hsub]
        exact congrArg Subtype.val ((Finset.equivFin J).symm_apply_apply ⟨z, hzJ⟩)
      · rintro ⟨j, rfl⟩
        have hnot : ¬ (m + j.val < m) := by omega
        simp only [suffixTuple_apply, ys, hnot, ↓reduceDIte]
        exact ((Finset.equivFin J).symm ⟨m + j.val - m, by omega⟩).2
    obtain ⟨u, p₀, q₀, p, hp, hΔ₀, hΔt₀, hcomp⟩ :=
      tildeDeltaPath_split_deltaPath_ybm hYBM hInv hND hys_inj m (by omega)
    let src := ybmTildeDeltaTupleSource hYBM hInv hND.2 hys_inj
    let qF := CategoryTheory.Quotient.functor (structRel σ)
    have hU_del := (ybmTildeDelta_eq_of_injective hYBM hInv hND.2 hys_inj himg_union hp).2
    have hJ_del := (ybmTildeDelta_eq_of_injective hYBM hInv hND.2 hsuf_inj himg_J hΔt₀).2
    let pref := prefixTuple (ybmTildeY hYBM hInv hND.2 hys_inj) m (by omega)
    have hpref_inj : Function.Injective pref := fun i j hij ↦ by
      have hij' := hij
      dsimp only [pref] at hij'
      rw [prefixTuple_apply, prefixTuple_apply] at hij'
      exact Fin.castLE_injective _ (ybmTildeY_injective hYBM hInv hND hys_inj hij')
    let K : Finset (Quiver.Star src) := Finset.univ.image pref
    have himg_K : ∀ z : Quiver.Star src, z ∈ K ↔ z ∈ Set.range pref := fun z ↦ by simp [K]
    have hK_del := (ybmDelta_eq_of_injective hYBM hInv hND.1 hpref_inj himg_K hΔ₀).2
    have hmap_comp : qF.map (p : (Paths.of V).obj src ⟶ (Paths.of V).obj Z.as) =
        qF.map (p₀ : (Paths.of V).obj src ⟶ (Paths.of V).obj u) ≫
        qF.map (q₀ : (Paths.of V).obj u ⟶ (Paths.of V).obj Z.as) := by
      rw [← hcomp]
      exact qF.map_comp (p₀ : (Paths.of V).obj src ⟶ _) (q₀ : (Paths.of V).obj u ⟶ _)
    have ht_eq : Quiver.Costar.mk t =
        Quiver.Costar.mk (qF.map (q₀ : (Paths.of V).obj u ⟶ (Paths.of V).obj Z.as)) :=
      hJ.trans hJ_del
    have hht_map : Quiver.Costar.mk (h ≫ t) =
        Quiver.Costar.mk (qF.map (p₀ : (Paths.of V).obj src ⟶ (Paths.of V).obj u) ≫
          qF.map (q₀ : (Paths.of V).obj u ⟶ (Paths.of V).obj Z.as)) := by
      rw [← hmap_comp]
      exact hht_eq.trans hU_del
    obtain ⟨hW, ht'⟩ := Sigma.mk.inj ht_eq
    have hW' : W = (StructCat.of σ).obj u := hW
    subst hW'
    obtain rfl : t = qF.map (q₀ : (Paths.of V).obj u ⟶ (Paths.of V).obj Z.as) := eq_of_heq ht'
    obtain ⟨hX, hht'⟩ := Sigma.mk.inj hht_map
    have hX' : X = (StructCat.of σ).obj src := hX
    subst hX'
    have hh_eq : h = qF.map (p₀ : (Paths.of V).obj src ⟶ (Paths.of V).obj u) :=
      IsRightCancellative.cancel_right _ (eq_of_heq hht')
    exact (ybmGarsideFamily_iff_exists_finset hYBM hInv hND.1 h).mpr
      ⟨K, hh_eq ▸ hK_del.symm⟩

end Perfection

/-! ### Section 4: Corollary `\label{cor:bounded}` -/

section Boundedness

variable {V : Type u} [Q : Quiver.{v} V] {σ : FixedHom (tensor Q Q) (tensor Q Q)}

/-- If `σ` is involutive and left-non-degenerate on a quiver with at least one arrow, then
`StructCat σ` contains a morphism of every finite length `k : ℕ`. -/
theorem exists_structCatLength_eq (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ)
    (hne : Nonempty (Quiver.Total V)) (k : ℕ) :
    ∃ (X Y : StructCat σ) (f : X ⟶ Y), structCatLength hInv hLND f = k := by
  have aux : ∀ n : ℕ, ∃ (a b : V) (f : (StructCat.of σ).obj a ⟶ (StructCat.of σ).obj b),
      Nonempty (Quiver.Star b) ∧ structCatLength hInv hLND f = n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨⟨a, b, x⟩⟩ := hne
      exact ⟨a, a, 𝟙 _, ⟨⟨b, x⟩⟩, structCatLength_id hInv hLND _⟩
    | succ m ih =>
      obtain ⟨a, b, f, ⟨⟨c, x⟩⟩, hlen⟩ := ih
      refine ⟨a, c, f ≫ (StructCat.of σ).map x, ⟨ybmStarTotal hLND x x⟩, ?_⟩
      rw [structCatLength_comp, hlen, structCatLength_of_map]
  obtain ⟨a, b, f, _, hlen⟩ := aux k
  exact ⟨(StructCat.of σ).obj a, (StructCat.of σ).obj b, f, hlen⟩

/-- Corollary `\label{cor:bounded}` (part 1): if every outgoing star `Quiver.Star a` is finite of
cardinality at most `n`, then every element of `ybmGarsideFamily σ` has length at most `n`. -/
theorem structCatLength_le_of_ybmGarsideFamily (hYBM : IsYangBaxterMap σ)
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) {n : ℕ}
    (hfin : ∀ a : V, Finite (Quiver.Star a))
    (hcard : ∀ a : V, Nat.card (Quiver.Star a) ≤ n)
    {X Y : StructCat σ} {f : X ⟶ Y} (hf : ybmGarsideFamily σ f) :
    structCatLength hInv hLND f ≤ n := by
  obtain ⟨I, hI⟩ := (ybmGarsideFamily_iff_exists_finset hYBM hInv hLND f).mp hf
  have hlen : structCatLength hInv hLND f = I.card := by
    have h1 : ∀ {Z : StructCat σ} {g : X ⟶ Z}, Quiver.Star.mk f = Quiver.Star.mk g →
        structCatLength hInv hLND f = structCatLength hInv hLND g := by
      intro Z g hg
      obtain ⟨rfl, hg'⟩ := Sigma.mk.inj hg
      rw [eq_of_heq hg']
    exact (h1 hI).trans (structCatLength_ybmDelta hYBM hInv hLND I)
  let _ : Finite (@Quiver.Star V Q X.as) := hfin (X.as : V)
  let _ : Fintype (@Quiver.Star V Q X.as) := Fintype.ofFinite _
  rw [hlen]
  calc I.card ≤ Fintype.card (@Quiver.Star V Q X.as) := Finset.card_le_univ I
    _ = Nat.card (@Quiver.Star V Q X.as) := (Nat.card_eq_fintype_card).symm
    _ ≤ n := hcard (X.as : V)

/-- Corollary `\label{cor:bounded}` (part 2): under uniform finite out-degree bound on a nonempty
quiver, there exists a morphism of `StructCat σ` outside `ybmGarsideFamily σ`. -/
theorem exists_not_ybmGarsideFamily (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hne : Nonempty (Quiver.Total V)) {n : ℕ}
    (hfin : ∀ a : V, Finite (Quiver.Star a))
    (hcard : ∀ a : V, Nat.card (Quiver.Star a) ≤ n) :
    ∃ (X Y : StructCat σ) (f : X ⟶ Y), ¬ ybmGarsideFamily σ f := by
  obtain ⟨X, Y, f, hlen⟩ := exists_structCatLength_eq hInv hLND hne (n + 1)
  refine ⟨X, Y, f, fun hf ↦ ?_⟩
  have hle := structCatLength_le_of_ybmGarsideFamily hYBM hInv hLND hfin hcard hf
  omega

/-- Corollary `\label{cor:bounded}` (part 3): under uniform finite out-degree bound on a nonempty
quiver, `ybmGarsideFamily σ` is a proper subfamily of all morphisms (`ybmGarsideFamily σ ≠ ⊤`). -/
theorem ybmGarsideFamily_ne_top (hYBM : IsYangBaxterMap σ) (hInv : IsInvolutive σ)
    (hLND : IsLeftNondegenerate σ) (hne : Nonempty (Quiver.Total V)) {n : ℕ}
    (hfin : ∀ a : V, Finite (Quiver.Star a))
    (hcard : ∀ a : V, Nat.card (Quiver.Star a) ≤ n) :
    ybmGarsideFamily σ ≠ ⊤ := by
  obtain ⟨X, Y, f, hnf⟩ := exists_not_ybmGarsideFamily hYBM hInv hLND hne hfin hcard
  intro htop
  exact hnf (by rw [htop]; trivial)

end Boundedness

/-! ### Section 5: Joint Witness on `codiscreteBoolXorYBM` -/

section Witnesses

/-- Joint witness on `codiscreteBoolXorYBM`: the minimal Garside family is perfect, every element
in it has length at most `2`, and it is strictly smaller than `StructCat codiscreteBoolXorYBM`. -/
theorem witness_codiscreteBoolXorYBM_perfect_bounded :
    IsPerfectGarsideFamily (ybmGarsideFamily codiscreteBoolXorYBM) ∧
    (∀ {X Y : StructCat codiscreteBoolXorYBM} (f : X ⟶ Y),
      ybmGarsideFamily codiscreteBoolXorYBM f →
      structCatLength isInvolutive_codiscreteBoolXorYBM
        isLeftNondegenerate_codiscreteBoolXorYBM f ≤ 2) ∧
    ybmGarsideFamily codiscreteBoolXorYBM ≠ ⊤ ∧
    ∃ (X Y : StructCat codiscreteBoolXorYBM) (f : X ⟶ Y),
      ¬ ybmGarsideFamily codiscreteBoolXorYBM f := by
  have hYBM := isYangBaxterMap_codiscreteBoolXorYBM
  have hInv := isInvolutive_codiscreteBoolXorYBM
  have hND := isNondegenerate_codiscreteBoolXorYBM
  have hne : Nonempty (Quiver.Total (Codiscrete Bool)) :=
    ⟨Quiver.Total.mk ⟨false⟩ ⟨true⟩ ()⟩
  have hstar_equiv (a : Codiscrete Bool) : Quiver.Star a ≃ Bool :=
    { toFun := fun s ↦ s.1.as
      invFun := fun b ↦ ⟨⟨b⟩, ()⟩
      left_inv := fun ⟨⟨_⟩, ⟨⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin : ∀ a : Codiscrete Bool, Finite (Quiver.Star a) :=
    fun a ↦ Finite.of_equiv Bool (hstar_equiv a).symm
  have hcard : ∀ a : Codiscrete Bool, Nat.card (Quiver.Star a) ≤ 2 := fun a ↦ by
    rw [Nat.card_congr (hstar_equiv a), Nat.card_eq_fintype_card, Fintype.card_bool]
  exact ⟨isPerfectGarsideFamily_ybmGarsideFamily hYBM hInv hND,
    fun _ hf ↦ structCatLength_le_of_ybmGarsideFamily hYBM hInv hND.1 hfin hcard hf,
    ybmGarsideFamily_ne_top hYBM hInv hND.1 hne hfin hcard,
    exists_not_ybmGarsideFamily hYBM hInv hND.1 hne hfin hcard⟩

end Witnesses

end Papers.arxiv_2503_10327
