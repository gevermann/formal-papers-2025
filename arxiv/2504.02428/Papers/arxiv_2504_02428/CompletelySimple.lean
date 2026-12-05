module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Semigroup
   Congruences and Subsemigroups of the Direct Square", arXiv:2504.02428v1,
   https://arxiv.org/abs/2504.02428v1, DOI: https://doi.org/10.1017/S0004972725100166. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Stability
public import Papers.arxiv_2504_02428.Defs

/-!
# Completely Simple, Stable, Periodic, Finite, and Inverse DSC Semigroups

This module formalizes Section 2 (*Completely Simple, Stable and Inverse semigroups*) and the
general Rees matrix DSC reduction from Section 3 of Callum Barber and Nik Ruškuc, *Semigroup
Congruences and Subsemigroups of the Direct Square* (`arXiv:2504.02428`):

- **Suschkewitsch's Theorem (`\cite[Theorem 3.3.1]{Ho95}`)**: Every Rees matrix semigroup
  $\mathcal{M}[G; I, \Lambda; P]$ over a group $G$ with nonempty index types $I, \Lambda$ is
  completely simple (`isCompletelySimple_reesMatrix`), and conversely every completely simple
  semigroup $S$ is multiplicatively isomorphic to a Rees matrix semigroup
  $\mathcal{M}[G; I, \Lambda; P]$ (`exists_reesMatrix_mulEquiv_of_isCompletelySimple`,
  `isCompletelySimple_iff_exists_reesMatrix_mulEquiv`).
- **Rees Matrix Diagonal Subsemigroups and Section 3 Generalization**: For any semigroup $S$ and
  sandwich matrix $P : \Lambda \to I \to S$:
  - $\mathcal{M}[S; I, \Lambda; P]$ is simple if and only if $S$ is simple
    (`reesMatrix_isSimple_iff`).
  - The paper's row and column diagonal subsemigroups (`reesMatrixRowDiagSubsemigroup`,
    `reesMatrixColDiagSubsemigroup`) force `Subsingleton I` and `Subsingleton Λ` whenever
    $\mathcal{M}[S; I, \Lambda; P]$ is DSC (`subsingleton_row_of_reesMatrix_isDSC`,
    `subsingleton_col_of_reesMatrix_isDSC`).
  - If $\mathcal{M}[S; I, \Lambda; P]$ is DSC (with $I, \Lambda$ nonempty), then $S$ is DSC
    (`reesMatrix_base_isDSC_of_isDSC`).
- **Theorem 2.2 (`\label{Completely simple}`)**: Every completely simple DSC semigroup is a group
  (`IsDSC.isGroupSemigroup_of_isCompletelySimple`).
- **Corollary 2.3 (`\label{stable semigroup}`)**: Every stable simple semigroup is completely simple
  (`IsStable.isCompletelySimple_of_isSimple`; in particular for finite simple semigroups,
  `isCompletelySimple_of_finite_of_isSimple`), and every nonempty stable DSC semigroup is a group
  (`IsDSC.isGroupSemigroup_of_isStable`).
- **Corollary 2.4 (`\label{periodic semigroup}`) & Corollary 2.5 (`\label{finite semigroup}`)**:
  A nonempty periodic (in particular, finite) semigroup is DSC if and only if it is a group
  (`isDSC_iff_isGroupSemigroup_of_isPeriodic`, `isDSC_iff_isGroupSemigroup_of_finite`).
- **Theorems 2.6 (`\label{Inverse semigroup}`) & 2.7 (`\label{Diagonal Inverse Subsemigroup}`)**:
  Using the natural partial order subsemigroup $\rho_\le = \{(x, y) \in S \times S : x \le y\}$
  (`naturalLESubsemigroup`), every nonempty inverse DSC semigroup is a group
  (`IsDSC.isGroupSemigroup_of_inverseSemigroup`), and every diagonal inverse subsemigroup of
  $S \times S$ is a congruence if and only if $S$ is a group
  (`forall_isDiagonalInverseSubsemigroup_isCongruence_iff_isGroupSemigroup`).
-/

public section

namespace Papers.arxiv_2504_02428

open Semigroup

/-! ### 1. Suschkewitsch's Theorem for Completely Simple Semigroups -/

section Suschkewitsch

/-- In a Rees matrix semigroup `ReesMatrix G I Λ P` over a group $G$, the element
$(i_0, (P(\lambda_0, i_0))^{-1}, \lambda_0)$ is idempotent. -/
theorem isIdempotentElem_reesMatrix_mk_inv_sandwich {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (l₀ : Λ) :
    IsIdempotentElem (⟨i₀, (P l₀ i₀)⁻¹, l₀⟩ : ReesMatrix G I Λ P) := by
  change (⟨i₀, (P l₀ i₀)⁻¹, l₀⟩ : ReesMatrix G I Λ P) * ⟨i₀, (P l₀ i₀)⁻¹, l₀⟩ =
    ⟨i₀, (P l₀ i₀)⁻¹, l₀⟩
  ext
  · rfl
  · simp only [ReesMatrix.mk_mul_mk, inv_mul_cancel, one_mul]
  · rfl

/-- Any idempotent $f = (i, g, \lambda)$ in `ReesMatrix G I Λ P` over a group $G$ satisfies
$g = (P(\lambda, i))^{-1}$. -/
theorem reesMatrix_val_eq_inv_sandwich_of_isIdempotentElem {G I Λ : Type*} [Group G]
    {P : Λ → I → G} {f : ReesMatrix G I Λ P} (hf : IsIdempotentElem f) :
    f.val = (P f.col f.row)⁻¹ := by
  have hval : f.val * P f.col f.row * f.val = f.val := congrArg ReesMatrix.val hf.eq
  have h1 : (f.val * P f.col f.row) * f.val = 1 * f.val := by
    rw [one_mul]
    exact hval
  exact eq_inv_of_mul_eq_one_left (mul_right_cancel h1)

/-- In a Rees matrix semigroup `ReesMatrix G I Λ P` over a group $G$, every idempotent
$(i_0, (P(\lambda_0, i_0))^{-1}, \lambda_0)$ is primitive. -/
theorem isPrimitiveIdempotent_reesMatrix_mk_inv_sandwich {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (i₀ : I) (l₀ : Λ) :
    IsPrimitiveIdempotent (⟨i₀, (P l₀ i₀)⁻¹, l₀⟩ : ReesMatrix G I Λ P) := by
  refine isPrimitiveIdempotent_iff.mpr
    ⟨isIdempotentElem_reesMatrix_mk_inv_sandwich P i₀ l₀, fun f hf hfe hef ↦ ?_⟩
  have hrow : f.row = i₀ := (congrArg ReesMatrix.row hef).symm
  have hcol : f.col = l₀ := (congrArg ReesMatrix.col hfe).symm
  have hval : f.val = (P l₀ i₀)⁻¹ := by
    rw [reesMatrix_val_eq_inv_sandwich_of_isIdempotentElem hf, hcol, hrow]
  exact ReesMatrix.ext hrow hval hcol

/-- Every Rees matrix semigroup `ReesMatrix G I Λ P` over a group $G$ is simple. -/
theorem isSimple_reesMatrix_of_group {G I Λ : Type*} [Group G] (P : Λ → I → G) :
    IsSimple (ReesMatrix G I Λ P) := by
  refine isSimple_iff_forall_exists_mul_mul.mpr fun x y ↦ ?_
  refine ⟨⟨y.row, (P x.col x.row)⁻¹, x.col⟩,
    ⟨x.row, (P x.col x.row)⁻¹ * (x.val⁻¹ * y.val), y.col⟩, ?_⟩
  ext
  · rfl
  · simp only [ReesMatrix.mul_val, ReesMatrix.mul_row, inv_mul_cancel, one_mul, mul_assoc,
      mul_inv_cancel_left]
  · rfl

/-- **Suschkewitsch's Theorem (forward direction, `\cite[Theorem 3.3.1]{Ho95}`)**: Every Rees
matrix semigroup $\mathcal{M}[G; I, \Lambda; P]$ over a group $G$ with nonempty index types
$I, \Lambda$ is completely simple. -/
theorem isCompletelySimple_reesMatrix {G I Λ : Type*} [Group G] [Nonempty I] [Nonempty Λ]
    (P : Λ → I → G) : IsCompletelySimple (ReesMatrix G I Λ P) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  exact isCompletelySimple_iff.mpr
    ⟨inferInstance, isSimple_reesMatrix_of_group P, ⟨i₀, (P l₀ i₀)⁻¹, l₀⟩,
     isPrimitiveIdempotent_reesMatrix_mk_inv_sandwich P i₀ l₀⟩

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsPrimitiveIdempotent`. -/
theorem isPrimitiveIdempotent_iff_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) {e : S} :
    IsPrimitiveIdempotent (φ e) ↔ IsPrimitiveIdempotent e := by
  simp only [isPrimitiveIdempotent_iff]
  refine ⟨fun ⟨he, hprim⟩ ↦ ⟨φ.injective (by rw [map_mul, he.eq]), fun f hf hfe hef ↦ ?_⟩,
    fun ⟨he, hprim⟩ ↦ ⟨by rw [IsIdempotentElem, ← map_mul, he.eq], fun f hf hfe hef ↦ ?_⟩⟩
  · refine φ.injective (hprim (by rw [IsIdempotentElem, ← map_mul, hf.eq]) ?_ ?_)
    · rw [← map_mul, hfe]
    · rw [← map_mul, hef]
  · have hf' : IsIdempotentElem (φ.symm f) := by rw [IsIdempotentElem, ← map_mul, hf.eq]
    have hfe' : φ.symm f * e = φ.symm f :=
      φ.injective (by simp only [map_mul, MulEquiv.apply_symm_apply, hfe])
    have hef' : e * φ.symm f = φ.symm f :=
      φ.injective (by simp only [map_mul, MulEquiv.apply_symm_apply, hef])
    simpa using congrArg φ (hprim hf' hfe' hef')

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsCompletelySimple`. -/
theorem isCompletelySimple_iff_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) : IsCompletelySimple S ↔ IsCompletelySimple T := by
  simp only [isCompletelySimple_iff]
  refine ⟨fun ⟨⟨s₀⟩, hSimp, e, he⟩ ↦
      ⟨⟨φ s₀⟩, hSimp.of_surjective φ.toMulHom φ.surjective, φ e,
       (isPrimitiveIdempotent_iff_of_mulEquiv φ).mpr he⟩,
    fun ⟨⟨t₀⟩, hSimp, e, he⟩ ↦
      ⟨⟨φ.symm t₀⟩, hSimp.of_surjective φ.symm.toMulHom φ.symm.surjective, φ.symm e,
       (isPrimitiveIdempotent_iff_of_mulEquiv φ.symm).mpr he⟩⟩

/-- **Suschkewitsch's Theorem (structure direction, `\cite[Theorem 3.3.1]{Ho95}`)**: Every
completely simple semigroup $S$ in `Type u` is multiplicatively isomorphic to a Rees matrix
semigroup `ReesMatrix G I Λ P` for a group $G$ and nonempty index types $I, \Lambda$ in `Type u`. -/
theorem exists_reesMatrix_mulEquiv_of_isCompletelySimple.{u} {S : Type u} [Semigroup S]
    (hCS : IsCompletelySimple S) :
    ∃ (G I Λ : Type u) (_ : Group G) (_ : Nonempty I) (_ : Nonempty Λ) (P : Λ → I → G),
      Nonempty (S ≃* ReesMatrix G I Λ P) := by
  classical
  obtain ⟨_, hSimp, e₀, he₀⟩ := isCompletelySimple_iff.mp hCS
  obtain ⟨he₀_idem, he₀_min⟩ := isPrimitiveIdempotent_iff.mp he₀
  have he₀_sq : e₀ * e₀ = e₀ := he₀_idem.eq
  let G : Type u := {g : S // e₀ * g = g ∧ g * e₀ = g}
  let I : Type u := {a : S // a * e₀ = a ∧ e₀ * a = e₀}
  let Λ : Type u := {b : S // e₀ * b = b ∧ b * e₀ = e₀}
  have hI_ne : Nonempty I := ⟨⟨e₀, he₀_sq, he₀_sq⟩⟩
  have hΛ_ne : Nonempty Λ := ⟨⟨e₀, he₀_sq, he₀_sq⟩⟩
  let P : Λ → I → G := fun b a ↦
    ⟨b.1 * a.1, by rw [← mul_assoc, b.2.1], by rw [mul_assoc, a.2.1]⟩
  have hRInv : ∀ x : G, ∃ y : G, x.1 * y.1 = e₀ := fun x ↦ by
    obtain ⟨u, v, huv⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp x.1 e₀
    let u' : S := e₀ * u * e₀
    let v' : S := e₀ * v * e₀
    have hu'e : u' * e₀ = u' := by dsimp [u']; rw [mul_assoc, he₀_sq]
    have heu' : e₀ * u' = u' := by dsimp [u']; rw [← mul_assoc, ← mul_assoc, he₀_sq]
    have hv'e : v' * e₀ = v' := by dsimp [v']; rw [mul_assoc, he₀_sq]
    have hev' : e₀ * v' = v' := by dsimp [v']; rw [← mul_assoc, ← mul_assoc, he₀_sq]
    have huv' : u' * x.1 * v' = e₀ := by
      calc (e₀ * u * e₀) * x.1 * (e₀ * v * e₀)
          = e₀ * (u * (e₀ * x.1 * e₀) * v) * e₀ := by simp only [mul_assoc]
        _ = e₀ * (u * x.1 * v) * e₀ := by rw [x.2.1, x.2.2]
        _ = e₀ := by rw [huv, he₀_sq, he₀_sq]
    let f : S := x.1 * v' * u'
    have hf_idem : IsIdempotentElem f := by
      change (x.1 * v' * u') * (x.1 * v' * u') = x.1 * v' * u'
      calc (x.1 * v' * u') * (x.1 * v' * u')
          = x.1 * (v' * (u' * x.1 * v')) * u' := by simp only [mul_assoc]
        _ = x.1 * v' * u' := by rw [huv', hv'e]
    have hfe : f * e₀ = f := by
      change (x.1 * v' * u') * e₀ = x.1 * v' * u'
      rw [mul_assoc, hu'e]
    have hef : e₀ * f = f := by
      change e₀ * (x.1 * v' * u') = x.1 * v' * u'
      calc e₀ * (x.1 * v' * u') = (e₀ * x.1) * (v' * u') := by simp only [mul_assoc]
        _ = x.1 * v' * u' := by rw [x.2.1, ← mul_assoc]
    have hf_eq : f = e₀ := he₀_min hf_idem hfe hef
    refine ⟨⟨v' * u', by rw [← mul_assoc, hev'], by rw [mul_assoc, hu'e]⟩, ?_⟩
    simpa only [f, mul_assoc] using hf_eq
  have hLInv : ∀ x : G, ((hRInv x).choose).1 * x.1 = e₀ := fun x ↦ by
    let y := (hRInv x).choose
    have hxy : x.1 * y.1 = e₀ := (hRInv x).choose_spec
    let z := (hRInv y).choose
    have hyz : y.1 * z.1 = e₀ := (hRInv y).choose_spec
    calc y.1 * x.1 = (y.1 * x.1) * e₀ := by rw [mul_assoc, x.2.2]
      _ = (y.1 * x.1) * (y.1 * z.1) := by rw [hyz]
      _ = (y.1 * (x.1 * y.1)) * z.1 := by simp only [mul_assoc]
      _ = e₀ := by rw [hxy, y.2.2, hyz]
  let grpG : Group G :=
    { mul := fun x y ↦ ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2]⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
      one := ⟨e₀, he₀_sq, he₀_sq⟩
      one_mul := fun x ↦ Subtype.ext x.2.1
      mul_one := fun x ↦ Subtype.ext x.2.2
      inv := fun x ↦ (hRInv x).choose
      inv_mul_cancel := fun x ↦ Subtype.ext (hLInv x) }
  let _ : Group G := grpG
  have hmul_val : ∀ x y : G, (x * y).1 = x.1 * y.1 := fun _ _ ↦ rfl
  have hone_val : (1 : G).1 = e₀ := rfl
  have hmul_inv_val : ∀ x : G, x.1 * (x⁻¹).1 = e₀ := fun x ↦
    congrArg Subtype.val (mul_inv_cancel x)
  have hinv_mul_val : ∀ x : G, (x⁻¹).1 * x.1 = e₀ := fun x ↦
    congrArg Subtype.val (inv_mul_cancel x)
  let gOf : S → G := fun s ↦
    ⟨e₀ * s * e₀, by rw [← mul_assoc, ← mul_assoc, he₀_sq], by rw [mul_assoc, he₀_sq]⟩
  have hs_mid : ∀ s : S, s * ((gOf s)⁻¹).1 * s = s := fun s ↦ by
    obtain ⟨p, q, hpq⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp e₀ s
    let p₀ : S := p * e₀
    let q₀ : S := e₀ * q
    have hp₀e : p₀ * e₀ = p₀ := by dsimp [p₀]; rw [mul_assoc, he₀_sq]
    have heq₀ : e₀ * q₀ = q₀ := by dsimp [q₀]; rw [← mul_assoc, he₀_sq]
    have hp₀q₀ : p₀ * q₀ = s := by
      dsimp [p₀, q₀]
      calc (p * e₀) * (e₀ * q) = p * (e₀ * e₀) * q := by simp only [mul_assoc]
        _ = s := by rw [he₀_sq, hpq]
    let gp : G := ⟨e₀ * p₀, by rw [← mul_assoc, he₀_sq], by rw [mul_assoc, hp₀e]⟩
    let gq : G := ⟨q₀ * e₀, by rw [← mul_assoc, heq₀], by rw [mul_assoc, he₀_sq]⟩
    have hg_eq : gOf s = gp * gq := Subtype.ext (by
      change e₀ * s * e₀ = (e₀ * p₀) * (q₀ * e₀)
      rw [← hp₀q₀]
      simp only [mul_assoc])
    have hinv_eq : ((gOf s)⁻¹).1 = (gq⁻¹).1 * (gp⁻¹).1 := by
      rw [hg_eq, mul_inv_rev, hmul_val]
    have hgp_cancel : (gp⁻¹).1 * p₀ = e₀ := by
      calc (gp⁻¹).1 * p₀ = ((gp⁻¹).1 * e₀) * p₀ := by rw [(gp⁻¹).2.2]
        _ = (gp⁻¹).1 * (e₀ * p₀) := by rw [mul_assoc]
        _ = e₀ := hinv_mul_val gp
    have hgq_cancel : q₀ * (gq⁻¹).1 = e₀ := by
      calc q₀ * (gq⁻¹).1 = q₀ * (e₀ * (gq⁻¹).1) := by rw [(gq⁻¹).2.1]
        _ = (q₀ * e₀) * (gq⁻¹).1 := by rw [← mul_assoc]
        _ = e₀ := hmul_inv_val gq
    calc s * ((gOf s)⁻¹).1 * s
        = (p₀ * q₀) * ((gq⁻¹).1 * (gp⁻¹).1) * (p₀ * q₀) := by rw [hinv_eq, ← hp₀q₀]
      _ = p₀ * (q₀ * (gq⁻¹).1) * ((gp⁻¹).1 * p₀) * q₀ := by simp only [mul_assoc]
      _ = s := by rw [hgq_cancel, hgp_cancel, hp₀e, hp₀e, hp₀q₀]
  let rowOf : S → I := fun s ↦
    ⟨s * ((gOf s)⁻¹).1,
     by rw [mul_assoc, ((gOf s)⁻¹).2.2],
     by
       calc e₀ * (s * ((gOf s)⁻¹).1)
           = e₀ * (s * (e₀ * ((gOf s)⁻¹).1)) := by rw [((gOf s)⁻¹).2.1]
         _ = (e₀ * s * e₀) * ((gOf s)⁻¹).1 := by simp only [mul_assoc]
         _ = e₀ := hmul_inv_val (gOf s)⟩
  let colOf : S → Λ := fun s ↦
    ⟨((gOf s)⁻¹).1 * s,
     by rw [← mul_assoc, ((gOf s)⁻¹).2.1],
     by
       calc (((gOf s)⁻¹).1 * s) * e₀
           = (((gOf s)⁻¹).1 * e₀) * s * e₀ := by rw [((gOf s)⁻¹).2.2]
         _ = ((gOf s)⁻¹).1 * (e₀ * s * e₀) := by simp only [mul_assoc]
         _ = e₀ := hinv_mul_val (gOf s)⟩
  let isoRev : ReesMatrix G I Λ P ≃* S :=
    { toFun := fun x ↦ x.row.1 * x.val.1 * x.col.1
      invFun := fun s ↦ ⟨rowOf s, gOf s, colOf s⟩
      left_inv := fun ⟨a, g, b⟩ ↦ by
        let s : S := a.1 * g.1 * b.1
        have hgOf : gOf s = g := Subtype.ext (by
          change e₀ * (a.1 * g.1 * b.1) * e₀ = g.1
          calc e₀ * (a.1 * g.1 * b.1) * e₀
              = (e₀ * a.1) * g.1 * (b.1 * e₀) := by simp only [mul_assoc]
            _ = g.1 := by rw [a.2.2, b.2.2, g.2.1, g.2.2])
        have hbg : b.1 * (g⁻¹).1 = (g⁻¹).1 := by
          calc b.1 * (g⁻¹).1 = b.1 * (e₀ * (g⁻¹).1) := by rw [(g⁻¹).2.1]
            _ = (b.1 * e₀) * (g⁻¹).1 := by rw [← mul_assoc]
            _ = (g⁻¹).1 := by rw [b.2.2, (g⁻¹).2.1]
        have hga : (g⁻¹).1 * a.1 = (g⁻¹).1 := by
          calc (g⁻¹).1 * a.1 = ((g⁻¹).1 * e₀) * a.1 := by rw [(g⁻¹).2.2]
            _ = (g⁻¹).1 * (e₀ * a.1) := by rw [mul_assoc]
            _ = (g⁻¹).1 := by rw [a.2.2, (g⁻¹).2.2]
        have hrow : rowOf s = a := Subtype.ext (by
          change s * ((gOf s)⁻¹).1 = a.1
          rw [hgOf]
          calc (a.1 * g.1 * b.1) * (g⁻¹).1
              = a.1 * g.1 * (b.1 * (g⁻¹).1) := by simp only [mul_assoc]
            _ = a.1 * (g.1 * (g⁻¹).1) := by rw [hbg, mul_assoc]
            _ = a.1 := by rw [hmul_inv_val g, a.2.1])
        have hcol : colOf s = b := Subtype.ext (by
          change ((gOf s)⁻¹).1 * s = b.1
          rw [hgOf]
          calc (g⁻¹).1 * (a.1 * g.1 * b.1)
              = ((g⁻¹).1 * a.1) * g.1 * b.1 := by simp only [mul_assoc]
            _ = ((g⁻¹).1 * g.1) * b.1 := by rw [hga]
            _ = b.1 := by rw [hinv_mul_val g, b.2.1])
        exact ReesMatrix.ext hrow hgOf hcol
      right_inv := fun s ↦ by
        change (s * ((gOf s)⁻¹).1) * (e₀ * s * e₀) * (((gOf s)⁻¹).1 * s) = s
        calc (s * ((gOf s)⁻¹).1) * (e₀ * s * e₀) * (((gOf s)⁻¹).1 * s)
            = (s * (((gOf s)⁻¹).1 * e₀) * s) * ((e₀ * ((gOf s)⁻¹).1) * s) := by
              simp only [mul_assoc]
          _ = (s * ((gOf s)⁻¹).1 * s) * ((gOf s)⁻¹).1 * s := by
              rw [((gOf s)⁻¹).2.2, ((gOf s)⁻¹).2.1, ← mul_assoc]
          _ = s := by rw [hs_mid s, hs_mid s]
      map_mul' := fun x y ↦ by
        change x.row.1 * (x.val.1 * (x.col.1 * y.row.1) * y.val.1) * y.col.1 =
          (x.row.1 * x.val.1 * x.col.1) * (y.row.1 * y.val.1 * y.col.1)
        simp only [mul_assoc] }
  exact ⟨G, I, Λ, grpG, hI_ne, hΛ_ne, P, ⟨isoRev.symm⟩⟩

/-- **Suschkewitsch's Theorem (`\cite[Theorem 3.3.1]{Ho95}`, lines 280–286)**: A semigroup $S$ in
`Type u` is completely simple if and only if it is multiplicatively isomorphic to a Rees matrix
semigroup $\mathcal{M}[G; I, \Lambda; P]$ over a group $G$ and nonempty index types $I, \Lambda$ in
`Type u`. -/
theorem isCompletelySimple_iff_exists_reesMatrix_mulEquiv.{u} {S : Type u} [Semigroup S] :
    IsCompletelySimple S ↔
      ∃ (G I Λ : Type u) (_ : Group G) (_ : Nonempty I) (_ : Nonempty Λ) (P : Λ → I → G),
        Nonempty (S ≃* ReesMatrix G I Λ P) :=
  ⟨exists_reesMatrix_mulEquiv_of_isCompletelySimple,
   fun ⟨_, _, _, _, _, _, P, ⟨φ⟩⟩ ↦
     (isCompletelySimple_iff_of_mulEquiv φ).mpr (isCompletelySimple_reesMatrix P)⟩

end Suschkewitsch

/-! ### 2. Rees Matrix Diagonal Subsemigroups, Section 3 Reduction, and Theorem 2.2 -/

section ReesMatrixDSC

variable {S I Λ : Type*} [Semigroup S]

/-- **Section 3 (`\cite[Corollary 3.1.2]{Ho95}`, line 389)**: For nonempty $S, I, \Lambda$ and any
sandwich matrix $P : \Lambda \to I \to S$, the Rees matrix semigroup $\mathcal{M}[S; I, \Lambda; P]$
is simple if and only if $S$ is simple. -/
theorem reesMatrix_isSimple_iff [Nonempty S] [Nonempty I] [Nonempty Λ] {P : Λ → I → S} :
    IsSimple (ReesMatrix S I Λ P) ↔ IsSimple S := by
  refine ⟨fun hM ↦ isSimple_iff_forall_exists_mul_mul.mpr fun a b ↦ ?_,
    fun hS ↦ isSimple_iff_forall_exists_mul_mul.mpr fun x y ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨l₀⟩ := ‹Nonempty Λ›
    obtain ⟨u, v, huv⟩ :=
      isSimple_iff_forall_exists_mul_mul.mp hM ⟨i₀, a, l₀⟩ ⟨i₀, b, l₀⟩
    exact ⟨u.val * P u.col i₀, P l₀ v.row * v.val,
      by simpa only [ReesMatrix.mul_val, ReesMatrix.mul_row, ReesMatrix.mul_col, mul_assoc] using
        congrArg ReesMatrix.val huv⟩
  · obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨u, v, huv⟩ := isSimple_iff_forall_exists_mul_mul.mp hS
      (P y.col x.row * x.val * P x.col y.row * s₀) y.val
    exact ⟨⟨y.row, u, y.col⟩, ⟨y.row, s₀ * v, y.col⟩,
      ReesMatrix.ext rfl
        (by simpa only [ReesMatrix.mul_val, ReesMatrix.mul_row, ReesMatrix.mul_col, mul_assoc]
          using huv) rfl⟩

/-- The row-separation diagonal subsemigroup $\rho_{i, k}$ of
$\mathcal{M}[S; I, \Lambda; P] \times \mathcal{M}[S; I, \Lambda; P]$ from the proof of Theorem 2.2
(lines 296–299):
$\rho_{i, k} = \{((i, g, j), (k, h, j))\} \cup \{((l, g, j), (l, h, j))\}$. -/
def reesMatrixRowDiagSubsemigroup (P : Λ → I → S) (i k : I) :
    Subsemigroup (ReesMatrix S I Λ P × ReesMatrix S I Λ P) where
  carrier := {p | p.1.col = p.2.col ∧ ((p.1.row = i ∧ p.2.row = k) ∨ p.1.row = p.2.row)}
  mul_mem' hp hq := ⟨hq.1, hp.2⟩

@[simp, grind =] theorem mem_reesMatrixRowDiagSubsemigroup_iff {P : Λ → I → S} {i k : I}
    {x y : ReesMatrix S I Λ P} :
    (x, y) ∈ reesMatrixRowDiagSubsemigroup P i k ↔
      x.col = y.col ∧ ((x.row = i ∧ y.row = k) ∨ x.row = y.row) := Iff.rfl

/-- `reesMatrixRowDiagSubsemigroup P i k` is a diagonal subsemigroup of
`ReesMatrix S I Λ P × ReesMatrix S I Λ P` (line 300). -/
theorem isDiagonalSubsemigroup_reesMatrixRowDiagSubsemigroup (P : Λ → I → S) (i k : I) :
    IsDiagonalSubsemigroup (reesMatrixRowDiagSubsemigroup P i k) :=
  isDiagonalSubsemigroup_iff.mpr fun _ ↦ ⟨rfl, Or.inr rfl⟩

/-- If `ReesMatrix S I Λ P` is DSC and $S, \Lambda$ are nonempty, then $|I| \le 1$
(`Subsingleton I`, lines 295–304 & 390). -/
theorem subsingleton_row_of_reesMatrix_isDSC [Nonempty S] [Nonempty Λ] {P : Λ → I → S}
    (hDSC : IsDSC (ReesMatrix S I Λ P)) : Subsingleton I := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨l₀⟩ := ‹Nonempty Λ›
  refine ⟨fun i k ↦ ?_⟩
  have hcon := isDSC_iff.mp hDSC (reesMatrixRowDiagSubsemigroup P i k)
    (isDiagonalSubsemigroup_reesMatrixRowDiagSubsemigroup P i k)
  have hmem : ((⟨i, s₀, l₀⟩ : ReesMatrix S I Λ P), ⟨k, s₀, l₀⟩) ∈
      reesMatrixRowDiagSubsemigroup P i k := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hsymm := (mem_reesMatrixRowDiagSubsemigroup_iff.mp (hcon.symm hmem)).2
  rcases hsymm with ⟨hki, _⟩ | hki
  · exact hki.symm
  · exact hki.symm

/-- The dual column-separation diagonal subsemigroup $\rho'_{j_1, j_2}$ of
$\mathcal{M}[S; I, \Lambda; P] \times \mathcal{M}[S; I, \Lambda; P]$ (line 304):
$\rho'_{j_1, j_2} = \{((i, g, j_1), (i, h, j_2))\} \cup \{((i, g, j), (i, h, j))\}$. -/
def reesMatrixColDiagSubsemigroup (P : Λ → I → S) (j₁ j₂ : Λ) :
    Subsemigroup (ReesMatrix S I Λ P × ReesMatrix S I Λ P) where
  carrier := {p | p.1.row = p.2.row ∧ ((p.1.col = j₁ ∧ p.2.col = j₂) ∨ p.1.col = p.2.col)}
  mul_mem' hp hq := ⟨hp.1, hq.2⟩

@[simp, grind =] theorem mem_reesMatrixColDiagSubsemigroup_iff {P : Λ → I → S} {j₁ j₂ : Λ}
    {x y : ReesMatrix S I Λ P} :
    (x, y) ∈ reesMatrixColDiagSubsemigroup P j₁ j₂ ↔
      x.row = y.row ∧ ((x.col = j₁ ∧ y.col = j₂) ∨ x.col = y.col) := Iff.rfl

/-- `reesMatrixColDiagSubsemigroup P j₁ j₂` is a diagonal subsemigroup of
`ReesMatrix S I Λ P × ReesMatrix S I Λ P`. -/
theorem isDiagonalSubsemigroup_reesMatrixColDiagSubsemigroup (P : Λ → I → S) (j₁ j₂ : Λ) :
    IsDiagonalSubsemigroup (reesMatrixColDiagSubsemigroup P j₁ j₂) :=
  isDiagonalSubsemigroup_iff.mpr fun _ ↦ ⟨rfl, Or.inr rfl⟩

/-- If `ReesMatrix S I Λ P` is DSC and $S, I$ are nonempty, then $|\Lambda| \le 1$
(`Subsingleton Λ`, lines 304 & 390). -/
theorem subsingleton_col_of_reesMatrix_isDSC [Nonempty S] [Nonempty I] {P : Λ → I → S}
    (hDSC : IsDSC (ReesMatrix S I Λ P)) : Subsingleton Λ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨fun j₁ j₂ ↦ ?_⟩
  have hcon := isDSC_iff.mp hDSC (reesMatrixColDiagSubsemigroup P j₁ j₂)
    (isDiagonalSubsemigroup_reesMatrixColDiagSubsemigroup P j₁ j₂)
  have hmem : ((⟨i₀, s₀, j₁⟩ : ReesMatrix S I Λ P), ⟨i₀, s₀, j₂⟩) ∈
      reesMatrixColDiagSubsemigroup P j₁ j₂ := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hsymm := (mem_reesMatrixColDiagSubsemigroup_iff.mp (hcon.symm hmem)).2
  rcases hsymm with ⟨hj, _⟩ | hj
  · exact hj.symm
  · exact hj.symm

/-- **Section 3 Rees matrix DSC reduction (lines 390–399)**: If a Rees matrix semigroup
$\mathcal{M}[S; I, \Lambda; P]$ with nonempty index types $I, \Lambda$ is DSC, then the base
semigroup $S$ is also DSC. -/
theorem reesMatrix_base_isDSC_of_isDSC [Nonempty I] [Nonempty Λ] {P : Λ → I → S}
    (hDSC : IsDSC (ReesMatrix S I Λ P)) : IsDSC S := by
  by_cases hNe : Nonempty S
  · have : Subsingleton I := subsingleton_row_of_reesMatrix_isDSC hDSC
    have : Subsingleton Λ := subsingleton_col_of_reesMatrix_isDSC hDSC
    obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨l₀⟩ := ‹Nonempty Λ›
    rw [isDSC_iff]
    intro ρ hdiag
    have hdiag' := isDiagonalSubsemigroup_iff.mp hdiag
    let ρ' : Subsemigroup (ReesMatrix S I Λ P × ReesMatrix S I Λ P) :=
      { carrier := {p | (p.1.val, p.2.val) ∈ ρ}
        mul_mem' := fun {p q} hp hq ↦ by
          change (p.1.val * P p.1.col q.1.row * q.1.val,
            p.2.val * P p.2.col q.2.row * q.2.val) ∈ ρ
          rw [Subsingleton.elim p.1.col l₀, Subsingleton.elim p.2.col l₀,
            Subsingleton.elim q.1.row i₀, Subsingleton.elim q.2.row i₀]
          exact ρ.mul_mem (ρ.mul_mem hp (hdiag' (P l₀ i₀))) hq }
    have hdiag_ρ' : IsDiagonalSubsemigroup ρ' :=
      isDiagonalSubsemigroup_iff.mpr fun x ↦ hdiag' x.val
    have hcon' := isDSC_iff.mp hDSC ρ' hdiag_ρ'
    rw [isCongruenceSubsemigroup_iff, isSymmetricSubsemigroup_iff, isTransitiveSubsemigroup_iff]
    refine ⟨hdiag, fun x y hxy ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
    · have hxy' : ((⟨i₀, x, l₀⟩ : ReesMatrix S I Λ P), ⟨i₀, y, l₀⟩) ∈ ρ' := hxy
      exact hcon'.symm hxy'
    · have hxy' : ((⟨i₀, x, l₀⟩ : ReesMatrix S I Λ P), ⟨i₀, y, l₀⟩) ∈ ρ' := hxy
      have hyz' : ((⟨i₀, y, l₀⟩ : ReesMatrix S I Λ P), ⟨i₀, z, l₀⟩) ∈ ρ' := hyz
      exact hcon'.trans hxy' hyz'
  · have : IsEmpty S := not_nonempty_iff.mp hNe
    exact isDSC_of_subsingleton S

/-- When $I$ and $\Lambda$ are nonempty subsingletons ($|I| = |\Lambda| = 1$), the Rees matrix
semigroup $\mathcal{M}[G; I, \Lambda; P]$ over a group $G$ is multiplicatively isomorphic to $G$
(line 305). -/
noncomputable def reesMatrixMulEquivOfSubsingleton {G I Λ : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] [Subsingleton I] [Subsingleton Λ] (P : Λ → I → G) :
    ReesMatrix G I Λ P ≃* G :=
  let i₀ : I := Classical.choice ‹Nonempty I›
  let l₀ : Λ := Classical.choice ‹Nonempty Λ›
  { toFun := fun x ↦ x.val * P l₀ i₀
    invFun := fun g ↦ ⟨i₀, g * (P l₀ i₀)⁻¹, l₀⟩
    left_inv := fun x ↦ ReesMatrix.ext (Subsingleton.elim i₀ x.row)
      (mul_inv_cancel_right x.val (P l₀ i₀)) (Subsingleton.elim l₀ x.col)
    right_inv := fun g ↦ inv_mul_cancel_right g (P l₀ i₀)
    map_mul' := fun x y ↦ by
      change (x.val * P x.col y.row * y.val) * P l₀ i₀ =
        (x.val * P l₀ i₀) * (y.val * P l₀ i₀)
      rw [Subsingleton.elim x.col l₀, Subsingleton.elim y.row i₀, mul_assoc] }

/-- **Theorem 2.2 (`\label{Completely simple}`, lines 288–306)**: Let $S$ be a completely simple
semigroup. If $S$ is DSC then $S$ is a group. -/
theorem IsDSC.isGroupSemigroup_of_isCompletelySimple
    (hCS : IsCompletelySimple S) (hDSC : IsDSC S) : IsGroupSemigroup S := by
  obtain ⟨G, I, Λ, _, _, _, P, ⟨e⟩⟩ := exists_reesMatrix_mulEquiv_of_isCompletelySimple hCS
  have hM : IsDSC (ReesMatrix G I Λ P) := (isDSC_iff_of_mulEquiv e).mp hDSC
  have : Subsingleton I := subsingleton_row_of_reesMatrix_isDSC hM
  have : Subsingleton Λ := subsingleton_col_of_reesMatrix_isDSC hM
  exact (MulEquiv.isGroupSemigroup_iff
    (e.trans (reesMatrixMulEquivOfSubsingleton P))).mpr (isGroupSemigroup_of_group G)

end ReesMatrixDSC

/-! ### 3. Corollaries 2.3, 2.4, and 2.5: Stable, Periodic, and Finite DSC Semigroups -/

section StablePeriodicFiniteDSC

variable {S : Type*} [Semigroup S]

/-- Local helper equipping a semigroup satisfying `IsGroupSemigroup S` with a `Group S` structure
whose underlying `Semigroup S` is definitionally `‹Semigroup S›`. -/
@[instance_reducible]
private noncomputable def groupOfIsGroupSemigroup (hS : IsGroupSemigroup S) : Group S :=
  let e := (isGroupSemigroup_iff_exists_identity_and_inv.mp hS).choose
  have he := (isGroupSemigroup_iff_exists_identity_and_inv.mp hS).choose_spec
  { ‹Semigroup S› with
    one := e
    one_mul := fun g ↦ (he.1 g).1
    mul_one := fun g ↦ (he.1 g).2
    inv := fun g ↦ (he.2 g).choose
    inv_mul_cancel := fun g ↦ (he.2 g).choose_spec.2 }

/-- **Rhodes–Steinberg (`\cite[Theorem A.4.15]{RS09}`, line 325)**: Every nonempty stable simple
semigroup is completely simple. -/
theorem IsStable.isCompletelySimple_of_isSimple [Nonempty S] (hSt : IsStable S)
    (hSimp : IsSimple S) : IsCompletelySimple S := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨e, _, he⟩ := memSubgroup_iff_exists_idempotent_greenH.mp
    (hSt.memSubgroup_of_greenJ_mul_self (isSimple_iff.mp hSimp x₀ (x₀ * x₀)))
  have hSt' := isStable_iff.mp hSt
  refine isCompletelySimple_iff.mpr
    ⟨⟨e⟩, hSimp, e, isPrimitiveIdempotent_iff.mpr ⟨he, fun f hf hfe hef ↦ ?_⟩⟩
  have hR : GreenR f e :=
    hef ▸ (@hSt' e f).1 (isSimple_iff.mp hSimp (e * f) e)
  have hL : GreenL f e :=
    hfe ▸ (@hSt' e f).2 (isSimple_iff.mp hSimp (f * e) e)
  exact eq_of_mem_greenHClass_of_isIdempotentElem he
    (mem_greenHClass_iff.mpr (greenH_iff.mpr ⟨hL, hR⟩)) hf

/-- All nonempty finite simple semigroups are completely simple (line 278). -/
theorem isCompletelySimple_of_finite_of_isSimple [Finite S] [Nonempty S] (hSimp : IsSimple S) :
    IsCompletelySimple S :=
  IsStable.isCompletelySimple_of_isSimple isStable_of_finite hSimp

/-- **Corollary 2.3 (`\label{stable semigroup}`, lines 327–329)**: Let $S$ be a nonempty stable
semigroup. If $S$ is DSC then $S$ is a group. -/
theorem IsDSC.isGroupSemigroup_of_isStable [Nonempty S] (hSt : IsStable S) (hDSC : IsDSC S) :
    IsGroupSemigroup S :=
  hDSC.isGroupSemigroup_of_isCompletelySimple
    (IsStable.isCompletelySimple_of_isSimple hSt hDSC.isSimple)

private lemma ppow_mem_subsemigroup {T : Type*} [Semigroup T] (ρ : Subsemigroup T) {x : T}
    (hx : x ∈ ρ) (k : ℕ+) : ppow x k ∈ ρ := by
  induction k using PNat.recOn with
  | one => simpa only [ppow_one] using hx
  | succ m ih =>
    rw [ppow_succ]
    exact ρ.mul_mem ih hx

private lemma exists_pnat_pow_eq_one_of_isPeriodic_group {G : Type*} [Group G]
    (hP : IsPeriodic G) (x : G) : ∃ a : ℕ+, x ^ (a : ℕ) = 1 := by
  obtain ⟨a, ha⟩ :=
    (memSubgroup_iff_exists_ppow_succ_eq_of_isPeriodic hP x).mp (Group.isUnionOfGroups G x)
  rw [ppow_add, ppow_one, ppow_eq_pow] at ha
  exact ⟨a, mul_left_cancel (ha.trans (mul_one x).symm)⟩

/-- Any periodic group is a DSC semigroup (lines 343–345). -/
theorem isDSC_of_isPeriodic_group {G : Type*} [Group G] (hP : IsPeriodic G) : IsDSC G := by
  rw [isDSC_iff]
  intro ρ hdiag
  refine isCongruenceSubsemigroup_of_isDiagonalSubsemigroup_of_inv_mem hdiag fun x y hxy ↦ ?_
  obtain ⟨a, ha⟩ := exists_pnat_pow_eq_one_of_isPeriodic_group hP x
  obtain ⟨b, hb⟩ := exists_pnat_pow_eq_one_of_isPeriodic_group hP y
  have hxab : x ^ ((a : ℕ) * (b : ℕ)) = 1 := by rw [pow_mul, ha, one_pow]
  have hyab : y ^ ((a : ℕ) * (b : ℕ)) = 1 := by rw [mul_comm, pow_mul, hb, one_pow]
  have hab_pos : 1 ≤ (a : ℕ) * (b : ℕ) := Nat.mul_pos a.pos b.pos
  rcases eq_or_lt_of_le hab_pos with hab1 | hab_gt
  · have hx1 : x = 1 := by simpa only [← hab1, pow_one] using hxab
    have hy1 : y = 1 := by simpa only [← hab1, pow_one] using hyab
    rw [hx1, hy1, inv_one]
    exact isDiagonalSubsemigroup_iff.mp hdiag 1
  · let k : ℕ+ := ⟨(a : ℕ) * (b : ℕ) - 1, Nat.sub_pos_of_lt hab_gt⟩
    have hk_succ : (k : ℕ) + 1 = (a : ℕ) * (b : ℕ) := Nat.sub_add_cancel hab_pos
    have hmem : ppow (x, y) k ∈ ρ := ppow_mem_subsemigroup ρ hxy k
    have hppow : ppow (x, y) k = (x⁻¹, y⁻¹) := by
      rw [ppow_eq_pow, Prod.pow_mk]
      have hx_inv : x ^ (k : ℕ) = x⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, hk_succ, hxab])
      have hy_inv : y ^ (k : ℕ) = y⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, hk_succ, hyab])
      exact Prod.ext hx_inv hy_inv
    exact hppow ▸ hmem

/-- **Corollary 2.4 (`\label{periodic semigroup}`, lines 334–345)**: Let $S$ be a nonempty periodic
semigroup. Then $S$ is DSC if and only if $S$ is a group. -/
theorem isDSC_iff_isGroupSemigroup_of_isPeriodic [Nonempty S] (hP : IsPeriodic S) :
    IsDSC S ↔ IsGroupSemigroup S := by
  refine ⟨fun hDSC ↦ hDSC.isGroupSemigroup_of_isStable (isStable_of_isPeriodic hP),
    fun hG ↦ ?_⟩
  let _ : Group S := groupOfIsGroupSemigroup hG
  exact isDSC_of_isPeriodic_group hP

/-- **Corollary 2.5 (`\label{finite semigroup}`, lines 348–351)**: Let $S$ be a nonempty finite
semigroup. Then $S$ is DSC if and only if $S$ is a group. -/
theorem isDSC_iff_isGroupSemigroup_of_finite [Nonempty S] [Finite S] :
    IsDSC S ↔ IsGroupSemigroup S :=
  isDSC_iff_isGroupSemigroup_of_isPeriodic (IsPeriodic.of_finite S)

end StablePeriodicFiniteDSC

/-! ### 4. Theorems 2.6 and 2.7: Inverse Semigroups and Diagonal Inverse Subsemigroups -/

section InverseSemigroupDSC

variable {S : Type*} [InverseSemigroup S]

variable (S) in
/-- The natural partial order subsemigroup
$\rho_\le = \{(x, y) \in S \times S \colon x \le y\}$ on an inverse semigroup $S$
(lines 365–366). -/
def naturalLESubsemigroup : Subsemigroup (S × S) where
  carrier := {p : S × S | InverseSemigroup.NaturalLE p.1 p.2}
  mul_mem' hp hq := InverseSemigroup.NaturalLE.mul_mono hp hq

@[simp, grind =] theorem mem_naturalLESubsemigroup_iff {x y : S} :
    (x, y) ∈ naturalLESubsemigroup S ↔ InverseSemigroup.NaturalLE x y := Iff.rfl

variable (S) in
/-- `naturalLESubsemigroup S` is a diagonal subsemigroup of $S \times S$ (line 366). -/
theorem isDiagonalSubsemigroup_naturalLESubsemigroup :
    IsDiagonalSubsemigroup (naturalLESubsemigroup S) :=
  isDiagonalSubsemigroup_iff.mpr fun x ↦
    mem_naturalLESubsemigroup_iff.mpr (InverseSemigroup.NaturalLE.refl x)

/-- In an inverse semigroup $S$, for any two idempotents $e, f \in E(S)$, their product $e f$ is
below both $e$ and $f$ in `InverseSemigroup.NaturalLE`. -/
theorem naturalLE_mul_of_isIdempotentElem {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    InverseSemigroup.NaturalLE (e * f) e ∧ InverseSemigroup.NaturalLE (e * f) f := by
  have hef : IsIdempotentElem (e * f) := InverseSemigroup.mul_mem_idempotents he hf
  have hstar : star (e * f) = e * f := InverseSemigroup.star_eq_self_of_mem_idempotents hef
  refine ⟨InverseSemigroup.naturalLE_iff.mpr ?_, InverseSemigroup.naturalLE_iff.mpr ?_⟩
  · rw [hstar, mul_assoc e (e * f) (e * f), hef.eq, ← mul_assoc, he.eq]
  · rw [hstar, mul_assoc f (e * f) (e * f), hef.eq,
      InverseSemigroup.comm_of_idempotent hf hef, mul_assoc, hf.eq]

/-- If `naturalLESubsemigroup S` is symmetric, then all idempotents of $S$ are equal (and hence
primitive). -/
theorem subsingleton_idempotents_of_isSymmetric_naturalLESubsemigroup
    (hsym : IsSymmetricSubsemigroup (naturalLESubsemigroup S)) :
    ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e = f := by
  intro e f he hf
  obtain ⟨hle_e, hle_f⟩ := naturalLE_mul_of_isIdempotentElem he hf
  have he_eq : e * f = e :=
    InverseSemigroup.NaturalLE.antisymm hle_e
      (mem_naturalLESubsemigroup_iff.mp
        (isSymmetricSubsemigroup_iff.mp hsym (mem_naturalLESubsemigroup_iff.mpr hle_e)))
  have hf_eq : e * f = f :=
    InverseSemigroup.NaturalLE.antisymm hle_f
      (mem_naturalLESubsemigroup_iff.mp
        (isSymmetricSubsemigroup_iff.mp hsym (mem_naturalLESubsemigroup_iff.mpr hle_f)))
  exact he_eq.symm.trans hf_eq

/-- Every nonempty inverse DSC semigroup is completely simple (proof of Theorem 2.6, lines
364–367). -/
theorem IsDSC.isCompletelySimple_of_inverseSemigroup [Nonempty S] (hDSC : IsDSC S) :
    IsCompletelySimple S := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  have hcon := isDSC_iff.mp hDSC (naturalLESubsemigroup S)
    (isDiagonalSubsemigroup_naturalLESubsemigroup S)
  have hsub := subsingleton_idempotents_of_isSymmetric_naturalLESubsemigroup
    (isCongruenceSubsemigroup_iff.mp hcon).2.1
  let e₀ : S := a₀ * star a₀
  have he₀ : IsIdempotentElem e₀ := InverseSemigroup.mul_star_self_mem_idempotents a₀
  refine isCompletelySimple_iff.mpr
    ⟨⟨e₀⟩, hDSC.isSimple, e₀, isPrimitiveIdempotent_iff.mpr ⟨he₀, fun f hf _ _ ↦ hsub hf he₀⟩⟩

/-- **Theorem 2.6 (`\label{Inverse semigroup}`, lines 360–367)**: Let $S$ be a nonempty inverse
semigroup. If $S$ is DSC then $S$ is a group. -/
theorem IsDSC.isGroupSemigroup_of_inverseSemigroup [Nonempty S] (hDSC : IsDSC S) :
    IsGroupSemigroup S :=
  hDSC.isGroupSemigroup_of_isCompletelySimple hDSC.isCompletelySimple_of_inverseSemigroup

/-- A subsemigroup $\rho$ of an inverse semigroup $T$ is an *inverse subsemigroup* if it is closed
under `star`. -/
def IsInverseSubsemigroup {T : Type*} [InverseSemigroup T] (ρ : Subsemigroup T) : Prop :=
  ∀ ⦃x : T⦄, x ∈ ρ → star x ∈ ρ

lemma isInverseSubsemigroup_def {T : Type*} [InverseSemigroup T] (ρ : Subsemigroup T) :
    IsInverseSubsemigroup ρ = ∀ ⦃x : T⦄, x ∈ ρ → star x ∈ ρ := by rfl

@[simp, grind =] theorem isInverseSubsemigroup_iff {T : Type*} [InverseSemigroup T]
    {ρ : Subsemigroup T} :
    IsInverseSubsemigroup ρ ↔ ∀ ⦃x : T⦄, x ∈ ρ → star x ∈ ρ := Iff.rfl

/-- A subsemigroup $\rho \le S \times S$ of the direct square of an inverse semigroup $S$ is a
*diagonal inverse subsemigroup* if it contains the diagonal and is closed under componentwise
`star` $(x, y) \mapsto (x^*, y^*)$ (lines 369–378). -/
def IsDiagonalInverseSubsemigroup (ρ : Subsemigroup (S × S)) : Prop :=
  IsDiagonalSubsemigroup ρ ∧ ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (star x, star y) ∈ ρ

lemma isDiagonalInverseSubsemigroup_def (ρ : Subsemigroup (S × S)) :
    IsDiagonalInverseSubsemigroup ρ =
      (IsDiagonalSubsemigroup ρ ∧ ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (star x, star y) ∈ ρ) := by rfl

@[simp, grind =] theorem isDiagonalInverseSubsemigroup_iff {ρ : Subsemigroup (S × S)} :
    IsDiagonalInverseSubsemigroup ρ ↔
      IsDiagonalSubsemigroup ρ ∧ ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (star x, star y) ∈ ρ := Iff.rfl

variable (S) in
/-- `naturalLESubsemigroup S` is a diagonal inverse subsemigroup of $S \times S$ (line 378). -/
theorem isDiagonalInverseSubsemigroup_naturalLESubsemigroup :
    IsDiagonalInverseSubsemigroup (naturalLESubsemigroup S) :=
  ⟨isDiagonalSubsemigroup_naturalLESubsemigroup S,
   fun _ _ hxy ↦ mem_naturalLESubsemigroup_iff.mpr
     (InverseSemigroup.NaturalLE.star_mono (mem_naturalLESubsemigroup_iff.mp hxy))⟩

/-- **Theorem 2.7 (`\label{Diagonal Inverse Subsemigroup}`, lines 372–378)**: Let $S$ be a nonempty
inverse semigroup. Then every diagonal inverse subsemigroup of $S \times S$ is a congruence if and
only if $S$ is a group. -/
theorem forall_isDiagonalInverseSubsemigroup_isCongruence_iff_isGroupSemigroup [Nonempty S] :
    (∀ ρ : Subsemigroup (S × S), IsDiagonalInverseSubsemigroup ρ → IsCongruenceSubsemigroup ρ) ↔
      IsGroupSemigroup S := by
  refine ⟨fun h ↦ ?_, fun hG ρ hρ ↦ ?_⟩
  · have hcon := h (naturalLESubsemigroup S)
      (isDiagonalInverseSubsemigroup_naturalLESubsemigroup S)
    have hsub := subsingleton_idempotents_of_isSymmetric_naturalLESubsemigroup
      (isCongruenceSubsemigroup_iff.mp hcon).2.1
    let _ : Group S := InverseSemigroup.groupOfSubsingletonIdempotents hsub
    exact isGroupSemigroup_of_group S
  · let _ : Group S := groupOfIsGroupSemigroup hG
    have hρ' := isDiagonalInverseSubsemigroup_iff.mp hρ
    refine isCongruenceSubsemigroup_of_isDiagonalSubsemigroup_of_inv_mem hρ'.1 fun x y hxy ↦ ?_
    have hinv_eq : ∀ a : S, a⁻¹ = star a := fun a ↦
      (InverseSemigroup.isSemigroupInverse_iff_eq_star a a⁻¹).mp
        ⟨by rw [mul_inv_cancel, one_mul], by rw [inv_mul_cancel, one_mul]⟩
    rw [hinv_eq x, hinv_eq y]
    exact hρ'.2 hxy

end InverseSemigroupDSC

end Papers.arxiv_2504_02428
