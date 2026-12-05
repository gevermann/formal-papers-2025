module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.KnotTheory.PDCode.CrossingInsertion
public import TauCeti.KnotTheory.PDCode.DisjointUnion.Basic
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.GroupTheory.Perm.SwapFactors
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kauffman Bracket Polynomial of Link Shadow Diagrams

This module formalizes Section 2 of Franck Ramaharo, *The bracket polynomial of the Celtic link
shadow $CK_4^{2n}$* (`arXiv:2508.10410`). A link shadow diagram with `m` crossings is modeled by
`TauCeti.PDCode m`, and its shadow Kauffman bracket polynomial $\langle D \rangle \in \mathbb{Z}[x]$
is defined via the state sum $\sum_S x^{|S|}$ over all `2 ^ m` Kauffman states `S : Fin m → Bool`,
where `|S| = D.stateLoopCount S` is the number of disjoint circles obtained after smoothing every
crossing.

## Main declarations

* `Papers.arxiv_2508_10410.shadowBracketAt`: state-sum evaluation $\sum_S x^{|S|}$ in an
  arbitrary commutative semiring `R`.
* `Papers.arxiv_2508_10410.shadowBracket`: the integer polynomial bracket
  $\langle D \rangle \in \mathbb{Z}[x]$.
* `Papers.arxiv_2508_10410.circlePDCode`: the crossing-free single circle $\bigcirc$.
* `Papers.arxiv_2508_10410.shadowBracket_circle`: axiom $(\mathbf{K1})$,
  $\langle \bigcirc \rangle = x$.
* `Papers.arxiv_2508_10410.shadowBracket_circle_disjointUnion`: axiom $(\mathbf{K2})$,
  $\langle \bigcirc \sqcup D' \rangle = x \langle D' \rangle$.
* `Papers.arxiv_2508_10410.shadowBracket_insertCrossing`: axiom $(\mathbf{K3})$,
  crossing smoothing skein identity.
* `Papers.arxiv_2508_10410.connectedSumPDCode` and
  `Papers.arxiv_2508_10410.shadowBracketAt_connectedSum`: connected sum of shadow diagrams and
  $x \langle K \# K' \rangle = \langle K \rangle \langle K' \rangle$.

## Source correspondence

* `main.tex`:
  * State sum $\langle D \rangle = \sum_S x^{|S|}$ and coefficient interpretation:
    `shadowBracket`, `shadowBracket_coeff`.
  * Axioms $(\mathbf{K1})$--$(\mathbf{K3})$: `shadowBracket_circle`,
    `shadowBracket_circle_disjointUnion`, `shadowBracket_insertCrossing`.
  * Connected-sum formula: `shadowBracketAt_connectedSum`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm

section StateSum

variable {m : ℕ}

/-- State-sum evaluation of the shadow Kauffman bracket $\sum_S x^{|S|}$ of a link shadow `D`
at an element `x` of a commutative semiring `R`. -/
noncomputable def shadowBracketAt {R : Type*} [CommSemiring R] (D : PDCode m) (x : R) : R :=
  ∑ s : Fin m → Bool, x ^ D.stateLoopCount s

/-- Defining formula for `shadowBracketAt`. -/
theorem shadowBracketAt_def {R : Type*} [CommSemiring R] (D : PDCode m) (x : R) :
    shadowBracketAt D x = ∑ s : Fin m → Bool, x ^ D.stateLoopCount s := (rfl)

/-- The shadow Kauffman bracket polynomial $\langle D \rangle \in \mathbb{Z}[x]$ of a link shadow
diagram `D`. -/
noncomputable def shadowBracket (D : PDCode m) : Polynomial ℤ :=
  shadowBracketAt D Polynomial.X

/-- Defining formula for `shadowBracket`. -/
theorem shadowBracket_def (D : PDCode m) :
    shadowBracket D = ∑ s : Fin m → Bool, Polynomial.X ^ D.stateLoopCount s := (rfl)

/-- Evaluating `shadowBracket D` at `x` recovers `shadowBracketAt D x`. -/
@[simp]
theorem shadowBracket_eval {R : Type*} [CommRing R] (D : PDCode m) (x : R) :
    (shadowBracket D).eval₂ (Int.castRingHom R) x = shadowBracketAt D x := by
  rw [shadowBracket_def, shadowBracketAt_def, ← Polynomial.coe_eval₂RingHom, map_sum]
  simp

/-- The coefficient `[x^k] ⟨D⟩` counts the Kauffman states of `D` with `k` closed circles. -/
theorem shadowBracket_coeff (D : PDCode m) (k : ℕ) :
    (shadowBracket D).coeff k =
      ((Finset.univ.filter fun s : Fin m → Bool ↦ D.stateLoopCount s = k).card : ℤ) := by
  rw [shadowBracket_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext s
  simp [eq_comm]

/-- Relabelling half-edges and crossings preserves `shadowBracketAt`. -/
@[simp]
theorem shadowBracketAt_relabel {k : ℕ} {R : Type*} [CommSemiring R] (D : PDCode m)
    (half : Fin (4 * m) ≃ Fin (4 * k)) (cross : Fin m ≃ Fin k) (x : R) :
    shadowBracketAt (D.relabel half cross) x = shadowBracketAt D x := by
  let e : (Fin k → Bool) ≃ (Fin m → Bool) := Equiv.piCongrLeft (fun _ : Fin m ↦ Bool) cross.symm
  have he : (fun s : Fin k → Bool ↦ s ∘ cross) = e := by
    funext s i
    simp [e, Equiv.piCongrLeft_apply]
  refine Fintype.sum_bijective (fun s : Fin k → Bool ↦ s ∘ cross) ?_ _ _ fun s ↦ ?_
  · rw [he]
    exact e.bijective
  · rw [stateLoopCount_relabel]

/-- Relabelling half-edges and crossings preserves `shadowBracket`. -/
@[simp]
theorem shadowBracket_relabel {k : ℕ} (D : PDCode m)
    (half : Fin (4 * m) ≃ Fin (4 * k)) (cross : Fin m ≃ Fin k) :
    shadowBracket (D.relabel half cross) = shadowBracket D :=
  shadowBracketAt_relabel D half cross Polynomial.X

/-- Mirroring crossings preserves the shadow bracket, since shadow diagrams carry no over/under
crossing information. -/
@[simp]
theorem shadowBracketAt_mirror {R : Type*} [CommSemiring R] (D : PDCode m) (x : R) :
    shadowBracketAt D.mirror x = shadowBracketAt D x := by
  refine Fintype.sum_bijective (fun s i ↦ !(s i))
    (Function.Involutive.bijective fun s ↦ by funext i; simp) _ _ fun s ↦ ?_
  rw [stateLoopCount_mirror]

/-- Mirroring crossings preserves `shadowBracket`. -/
@[simp]
theorem shadowBracket_mirror (D : PDCode m) : shadowBracket D.mirror = shadowBracket D :=
  shadowBracketAt_mirror D Polynomial.X

end StateSum

section Axioms

/-- The single crossing-free circle $\bigcirc$ as a zero-crossing `PDCode`. -/
def circlePDCode : PDCode 0 where
  halfEdge := 1
  edgePair := PerfectMatching.mk 1 (fun x ↦ x.elim0) (fun x ↦ x.elim0)
  crossinglessComponentCount := 1
  overPair := fun i ↦ i.elim0

/-- Axiom $(\mathbf{K1})$: `shadowBracketAt circlePDCode x = x`. -/
@[simp]
theorem shadowBracketAt_circle {R : Type*} [CommSemiring R] (x : R) :
    shadowBracketAt circlePDCode x = x := by
  rw [shadowBracketAt_def, Fintype.sum_unique]
  simp [circlePDCode]

/-- Axiom $(\mathbf{K1})$: $\langle \bigcirc \rangle = x$ in $\mathbb{Z}[x]$. -/
@[simp]
theorem shadowBracket_circle : shadowBracket circlePDCode = Polynomial.X :=
  shadowBracketAt_circle Polynomial.X

/-- Disjoint union multiplies shadow brackets:
$\langle D \sqcup E \rangle = \langle D \rangle \langle E \rangle$. -/
@[simp]
theorem shadowBracketAt_disjointUnion {m k : ℕ} {R : Type*} [CommSemiring R]
    (D : PDCode m) (E : PDCode k) (x : R) :
    shadowBracketAt (D.disjointUnion E) x = shadowBracketAt D x * shadowBracketAt E x := by
  rw [shadowBracketAt_def, ← (Fin.appendEquiv m k).sum_comp]
  simp only [Fintype.sum_prod_type, funext (Fin.appendEquiv_apply m k _),
    stateLoopCount_disjointUnion, Function.comp_def, Fin.append_left, Fin.append_right,
    pow_add, shadowBracketAt_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Disjoint union multiplies `shadowBracket` in $\mathbb{Z}[x]$. -/
@[simp]
theorem shadowBracket_disjointUnion {m k : ℕ} (D : PDCode m) (E : PDCode k) :
    shadowBracket (D.disjointUnion E) = shadowBracket D * shadowBracket E :=
  shadowBracketAt_disjointUnion D E Polynomial.X

/-- Axiom $(\mathbf{K2})$: $\langle \bigcirc \sqcup D' \rangle = x \langle D' \rangle$. -/
theorem shadowBracketAt_circle_disjointUnion {m : ℕ} {R : Type*} [CommSemiring R]
    (D : PDCode m) (x : R) :
    shadowBracketAt (circlePDCode.disjointUnion D) x = x * shadowBracketAt D x := by
  rw [shadowBracketAt_disjointUnion, shadowBracketAt_circle]

/-- Axiom $(\mathbf{K2})$ in $\mathbb{Z}[x]$:
$\langle \bigcirc \sqcup D' \rangle = x \langle D' \rangle$. -/
theorem shadowBracket_circle_disjointUnion {m : ℕ} (D : PDCode m) :
    shadowBracket (circlePDCode.disjointUnion D) = Polynomial.X * shadowBracket D :=
  shadowBracketAt_circle_disjointUnion D Polynomial.X

/-- Axiom $(\mathbf{K3})$ for an inserted crossing: smoothing the new crossing in its two ways
splits the shadow bracket into the sum of the two reconnected diagrams. -/
theorem shadowBracketAt_insertCrossing {m : ℕ} {R : Type*} [CommSemiring R]
    (D : PDCode m) {p q : Fin (4 * m)} (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (b : Bool) (x : R) :
    shadowBracketAt (D.insertCrossing p q b) x =
      shadowBracketAt (D.reconnect p q) x +
        shadowBracketAt (D.reconnect p (D.edgePair.val q)) x := by
  rw [shadowBracketAt_def, shadowBracketAt_def, shadowBracketAt_def,
    ← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, stateLoopCount_insertCrossing hqp hqe,
    Fin.init_snoc, Fin.snoc_last, Bool.true_eq, Bool.false_eq]
  cases b <;> simp [add_comm]

/-- Axiom $(\mathbf{K3})$ in $\mathbb{Z}[x]$ for an inserted crossing. -/
theorem shadowBracket_insertCrossing {m : ℕ} (D : PDCode m) {p q : Fin (4 * m)}
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (b : Bool) :
    shadowBracket (D.insertCrossing p q b) =
      shadowBracket (D.reconnect p q) + shadowBracket (D.reconnect p (D.edgePair.val q)) :=
  shadowBracketAt_insertCrossing D hqp hqe b Polynomial.X

end Axioms

section ConnectedSum

/-- Connected sum of two PD-codes formed by taking their disjoint union and splicing the arc ending
at `p` in `K` with the arc ending at `q` in `K'`. -/
def connectedSumPDCode {m k : ℕ} (K : PDCode m) (K' : PDCode k)
    (p : Fin (4 * m)) (q : Fin (4 * k)) : PDCode (m + k) :=
  (K.disjointUnion K').reconnect
    (disjointUnionHalfEdgeEquiv m k (.inl p))
    (disjointUnionHalfEdgeEquiv m k (.inr q))

private theorem smoothingTurn_ne {m : ℕ} (D : PDCode m) (b : Fin m → Bool) (h : Fin (4 * m)) :
    D.smoothingTurn b h ≠ h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv m).surjective x
  simp [smoothingTurn_def]

private theorem involution_mul_swap_mul {α : Type*} [DecidableEq α] (S : Perm α)
    (hS : ∀ z, S (S z) = z) (u v : α) :
    S * Equiv.swap u v * S = Equiv.swap (S u) (S v) := by
  ext z
  simp only [Perm.mul_apply]
  by_cases h1 : S z = u
  · have hz : z = S u := by rw [← h1, hS]
    simp [hz, hS]
  · by_cases h2 : S z = v
    · have hz : z = S v := by rw [← h2, hS]
      simp [hz, hS]
    · have hz1 : z ≠ S u := fun h ↦ h1 (by rw [h, hS])
      have hz2 : z ≠ S v := fun h ↦ h2 (by rw [h, hS])
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hz1 hz2, hS]

private theorem not_sameCycle_involution_mul {α : Type*} (S E : Perm α)
    (hS : ∀ z, S (S z) = z) (hSne : ∀ z, S z ≠ z) (hE : ∀ z, E (E z) = z) (hEne : ∀ z, E z ≠ z)
    (y : α) : ¬ (S * E).SameCycle (S y) y := by
  rintro ⟨k, hk⟩
  let P := S * E
  have hS_inv : S * S = 1 := Perm.ext hS
  have hE_inv : E * E = 1 := Perm.ext hE
  have hS_eq_inv : S⁻¹ = S := inv_eq_iff_mul_eq_one.mpr hS_inv
  have hE_eq_inv : E⁻¹ = E := inv_eq_iff_mul_eq_one.mpr hE_inv
  have hSPS : S * P * S⁻¹ = P⁻¹ := by
    rw [hS_eq_inv]
    calc S * (S * E) * S = (S * S) * E * S := by simp [mul_assoc]
      _ = E * S := by rw [hS_inv, one_mul]
      _ = (S * E)⁻¹ := by rw [mul_inv_rev, hE_eq_inv, hS_eq_inv]
  have hconj_pow : ∀ n : ℤ, S ((P ^ n) (S y)) = (P ^ (-n)) y := fun n ↦ by
    have h1 := congrArg (fun σ : Perm α ↦ σ y) (conj_zpow (a := S) (b := P) (i := n))
    rw [hSPS, inv_zpow] at h1
    simpa [Perm.mul_apply, hS_eq_inv, hS] using h1.symm
  have hk' : (P ^ (-k)) y = S y := by
    have h1 := hconj_pow k
    change S ((P ^ k) (S y)) = (P ^ (-k)) y at h1
    rw [hk] at h1
    exact h1.symm
  obtain ⟨q, rfl | rfl⟩ : ∃ q, k = 2 * q ∨ k = 2 * q + 1 := ⟨k / 2, by omega⟩
  · let z := (P ^ q) (S y)
    have hz : S z = z := by
      calc S z = (P ^ (-q)) y := hconj_pow q
        _ = (P ^ (-q)) ((P ^ (2 * q)) (S y)) := by rw [hk]
        _ = ((P ^ (-q)) * (P ^ (2 * q))) (S y) := rfl
        _ = (P ^ (-q + 2 * q)) (S y) := by rw [← zpow_add]
        _ = z := by
            have hexp : -q + 2 * q = q := by omega
            rw [hexp]
    exact hSne z hz
  · let u := (P ^ (-(q + 1))) y
    have hSu : S u = (P ^ (-q)) y := by
      have h1 : (P ^ (-q)) y = (P ^ (q + 1)) (S y) := by
        calc (P ^ (-q)) y = (P ^ (-q)) ((P ^ (2 * q + 1)) (S y)) := by rw [hk]
          _ = ((P ^ (-q)) * (P ^ (2 * q + 1))) (S y) := rfl
          _ = (P ^ (-q + (2 * q + 1))) (S y) := by rw [← zpow_add]
          _ = (P ^ (q + 1)) (S y) := by
              have hexp : -q + (2 * q + 1) = q + 1 := by omega
              rw [hexp]
      have h2 := congrArg S (hconj_pow (q + 1))
      rw [hS] at h2
      rw [h1, ← h2]
    have hPu : P u = S u := by
      calc P u = (P * (P ^ (-(q + 1)))) y := rfl
        _ = (P ^ ((1 : ℤ) + -(q + 1))) y := by rw [← zpow_one_add]
        _ = (P ^ (-q)) y := by
            have hexp : (1 : ℤ) + -(q + 1) = -q := by omega
            rw [hexp]
        _ = S u := hSu.symm
    have hEu : E u = u := by
      have h1 : S (P u) = S (S u) := congrArg S hPu
      have h2 : S (P u) = E u := by
        change S (S (E u)) = E u
        exact hS (E u)
      rwa [h2, hS] at h1
    exact hEne u hEu

private theorem orbitCount_two_swaps_sumCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Finite α] [Finite β] (σ : Perm α) (τ : Perm β) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : ¬ σ.SameCycle a₂ a₁) (hb : ¬ τ.SameCycle b₂ b₁) :
    orbitCount (Perm.sumCongr σ τ * Equiv.swap (.inl a₁) (.inr b₁) *
      Equiv.swap (.inl a₂) (.inr b₂)) + 2 = orbitCount σ + orbitCount τ := by
  let P : Perm (α ⊕ β) := Perm.sumCongr σ τ
  let sw₁ : Perm (α ⊕ β) := Equiv.swap (.inl a₁) (.inr b₁)
  let sw₂ : Perm (α ⊕ β) := Equiv.swap (.inl a₂) (.inr b₂)
  have ha_ne : a₂ ≠ a₁ := fun h ↦ ha (h ▸ ⟨0, rfl⟩)
  have hb_ne : b₂ ≠ b₁ := fun h ↦ hb (h ▸ ⟨0, rfl⟩)
  have hsw1_a : sw₁ (.inl a₂) = .inl a₂ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [ha_ne]) (by simp)
  have hsw1_b : sw₁ (.inr b₂) = .inr b₂ :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hb_ne])
  have hnot₁ : ¬ SameCycle P (.inl a₁) (.inr b₁) := by
    rintro ⟨k, hk⟩
    simp [P] at hk
  have h₁ : orbitCount (P * sw₁) + 1 = orbitCount σ + orbitCount τ := by
    rw [orbitCount_mul_comm P sw₁,
      orbitCount_swap_mul_add_one_of_not_sameCycle hnot₁, orbitCount_sumCongr]
  have hnot₂ : ¬ SameCycle (P * sw₁) (.inl a₂) (.inr b₂) := by
    intro h
    rw [sameCycle_mul_comm_iff, hsw1_a, hsw1_b] at h
    rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul h with h' | ⟨hu, _⟩
    · obtain ⟨k, hk⟩ := h'
      simp [P] at hk
    · rcases hu with hu | hu
      · obtain ⟨k, hk⟩ := hu
        exact ha ⟨k, by simpa [P] using hk⟩
      · obtain ⟨k, hk⟩ := hu
        simp [P] at hk
  have h₂ : orbitCount (P * sw₁ * sw₂) + 1 = orbitCount (P * sw₁) := by
    rw [orbitCount_mul_comm (P * sw₁) sw₂,
      orbitCount_swap_mul_add_one_of_not_sameCycle hnot₂]
  change orbitCount (P * sw₁ * sw₂) + 2 = orbitCount σ + orbitCount τ
  omega

/-- Splicing an arc of `K` with an arc of `K'` merges two resolved circles into one:
`(connectedSumPDCode K K' p q).stateLoopCount (Fin.append s₁ s₂) + 1 =
  K.stateLoopCount s₁ + K'.stateLoopCount s₂`. -/
theorem stateLoopCount_connectedSumPDCode {m k : ℕ} (K : PDCode m) (K' : PDCode k)
    (p : Fin (4 * m)) (q : Fin (4 * k)) (s₁ : Fin m → Bool) (s₂ : Fin k → Bool) :
    (connectedSumPDCode K K' p q).stateLoopCount (Fin.append s₁ s₂) + 1 =
      K.stateLoopCount s₁ + K'.stateLoopCount s₂ := by
  have hL : (K.disjointUnion K').smoothingChoice (Fin.append s₁ s₂) ∘ Fin.castAdd k =
      K.smoothingChoice s₁ := by
    funext i
    cases hs : s₁ i <;> simp [hs]
  have hR : (K.disjointUnion K').smoothingChoice (Fin.append s₁ s₂) ∘ Fin.natAdd m =
      K'.smoothingChoice s₂ := by
    funext i
    cases hs : s₂ i <;> simp [hs]
  let S₁ := K.smoothingTurn (K.smoothingChoice s₁)
  let S₂ := K'.smoothingTurn (K'.smoothingChoice s₂)
  let S := Perm.sumCongr S₁ S₂
  let E := Perm.sumCongr K.edgePair.val K'.edgePair.val
  let a₁ := K.edgePair.val p
  let b₁ := q
  let sw := Equiv.swap (α := Fin (4 * m) ⊕ Fin (4 * k)) (.inl a₁) (.inr b₁)
  have hperm : (connectedSumPDCode K K' p q).statePerm (Fin.append s₁ s₂) =
      (disjointUnionHalfEdgeEquiv m k).permCongr (S * sw.permCongr E) := by
    have hep : (K.disjointUnion K').edgePair.val (disjointUnionHalfEdgeEquiv m k (.inl p)) =
        disjointUnionHalfEdgeEquiv m k (.inl a₁) := by
      simp [a₁, disjointUnion_edgePair_val]
    have hsw_congr : (disjointUnionHalfEdgeEquiv m k).permCongr sw =
        Equiv.swap (disjointUnionHalfEdgeEquiv m k (.inl a₁))
          (disjointUnionHalfEdgeEquiv m k (.inr b₁)) := by
      ext y
      obtain ⟨z, rfl⟩ := (disjointUnionHalfEdgeEquiv m k).surjective y
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      by_cases hz1 : z = .inl a₁
      · subst hz1; simp [sw]
      · by_cases hz2 : z = .inr b₁
        · subst hz2; simp [sw]
        · have hz1' : (disjointUnionHalfEdgeEquiv m k) z ≠
              (disjointUnionHalfEdgeEquiv m k) (.inl a₁) :=
            fun h ↦ hz1 ((disjointUnionHalfEdgeEquiv m k).injective h)
          have hz2' : (disjointUnionHalfEdgeEquiv m k) z ≠
              (disjointUnionHalfEdgeEquiv m k) (.inr b₁) :=
            fun h ↦ hz2 ((disjointUnionHalfEdgeEquiv m k).injective h)
          simp [sw, Equiv.swap_apply_of_ne_of_ne hz1 hz2, Equiv.swap_apply_of_ne_of_ne hz1' hz2']
    have hcongr2 : (disjointUnionHalfEdgeEquiv m k).permCongr (sw.permCongr E) =
        ((disjointUnionHalfEdgeEquiv m k).permCongr sw).permCongr
          ((disjointUnionHalfEdgeEquiv m k).permCongr E) := by
      ext y
      obtain ⟨z, rfl⟩ := (disjointUnionHalfEdgeEquiv m k).surjective y
      simp [Equiv.permCongr_def]
    rw [statePerm_def, connectedSumPDCode, smoothingTurn_reconnect, smoothingChoice_reconnect,
      smoothingTurn_disjointUnion, hL, hR, reconnect_edgePair_val, hep,
      ← hsw_congr, disjointUnion_edgePair_val, ← hcongr2, ← Equiv.permCongr_mul]
  have horb_conj : orbitCount (S * sw.permCongr E) =
      orbitCount ((S * E) * sw * Equiv.swap (.inl (S₁ a₁)) (.inr (S₂ b₁))) := by
    have hS : ∀ z, S (S z) = z := by
      rintro (x | x)
      · exact congrArg Sum.inl (K.smoothingTurn_apply_apply _ x)
      · exact congrArg Sum.inr (K'.smoothingTurn_apply_apply _ x)
    have hS_inv : S * S = 1 := Perm.ext hS
    have hsw_inv : sw * sw = 1 := Equiv.swap_mul_self _ _
    have hsw_symm : sw.symm = sw := Equiv.symm_swap _ _
    have hSsw : S * sw * S = Equiv.swap (.inl (S₁ a₁)) (.inr (S₂ b₁)) :=
      involution_mul_swap_mul S hS (.inl a₁) (.inr b₁)
    have hconj1 : sw * (sw.permCongr E * S) * sw⁻¹ = E * (sw * S * sw) := by
      rw [Perm.inv_def, hsw_symm]
      ext z
      simp only [Perm.mul_apply, Equiv.permCongr_apply, hsw_symm]
      rw [Equiv.swap_apply_self]
    have hconj2 : (sw * S * sw) * E =
        (sw * Equiv.swap (.inl (S₁ a₁)) (.inr (S₂ b₁))) * (S * E) := by
      calc (sw * S * sw) * E
          = (sw * S * sw) * (S * S) * E := by rw [hS_inv, mul_one]
        _ = (sw * (S * sw * S)) * (S * E) := by simp [mul_assoc]
        _ = (sw * Equiv.swap (.inl (S₁ a₁)) (.inr (S₂ b₁))) * (S * E) := by rw [hSsw]
    calc orbitCount (S * sw.permCongr E)
        = orbitCount (sw.permCongr E * S) := orbitCount_mul_comm _ _
      _ = orbitCount (sw * (sw.permCongr E * S) * sw⁻¹) := (orbitCount_conj sw _).symm
      _ = orbitCount (E * (sw * S * sw)) := by rw [hconj1]
      _ = orbitCount ((sw * S * sw) * E) := orbitCount_mul_comm _ _
      _ = orbitCount ((sw * Equiv.swap (.inl (S₁ a₁)) (.inr (S₂ b₁))) * (S * E)) := by
            rw [hconj2]
      _ = orbitCount ((S * E) * (sw * Equiv.swap (.inl (S₁ a₁)) (.inr (S₂ b₁)))) :=
            orbitCount_mul_comm _ _
      _ = orbitCount ((S * E) * sw * Equiv.swap (.inl (S₁ a₁)) (.inr (S₂ b₁))) := by
            rw [← mul_assoc]
  have horb_tot : orbitCount ((connectedSumPDCode K K' p q).statePerm (Fin.append s₁ s₂)) + 2 =
      orbitCount (K.statePerm s₁) + orbitCount (K'.statePerm s₂) := by
    rw [hperm, orbitCount_permCongr, horb_conj]
    have hSE : S * E = Perm.sumCongr (K.statePerm s₁) (K'.statePerm s₂) := by
      simp [S, E, S₁, S₂, statePerm_def, Perm.sumCongr_mul]
    rw [hSE]
    have ha : ¬ (K.statePerm s₁).SameCycle (S₁ a₁) a₁ := by
      rw [statePerm_def]
      exact not_sameCycle_involution_mul S₁ K.edgePair.val
        (K.smoothingTurn_apply_apply _) (smoothingTurn_ne K _)
        K.edgePair.apply_apply K.edgePair.apply_ne a₁
    have hb : ¬ (K'.statePerm s₂).SameCycle (S₂ b₁) b₁ := by
      rw [statePerm_def]
      exact not_sameCycle_involution_mul S₂ K'.edgePair.val
        (K'.smoothingTurn_apply_apply _) (smoothingTurn_ne K' _)
        K'.edgePair.apply_apply K'.edgePair.apply_ne b₁
    exact orbitCount_two_swaps_sumCongr (K.statePerm s₁) (K'.statePerm s₂) ha hb
  have h1 := K.one_le_stateLoopCount_of_componentCount_pos
    (by
      by_cases hm : m = 0
      · subst m
        have hpos : 0 < 4 * 0 := p.pos
        omega
      · exact K.componentCount_pos hm) s₁
  have h2 := K'.one_le_stateLoopCount_of_componentCount_pos
    (by
      by_cases hk : k = 0
      · subst k
        have hpos : 0 < 4 * 0 := q.pos
        omega
      · exact K'.componentCount_pos hk) s₂
  obtain ⟨d, hd⟩ := K.even_orbitCount_statePerm s₁
  obtain ⟨f, hf⟩ := K'.even_orbitCount_statePerm s₂
  rw [stateLoopCount_def] at h1
  rw [stateLoopCount_def] at h2
  rw [connectedSumPDCode] at horb_tot
  rw [stateLoopCount_def, stateLoopCount_def, stateLoopCount_def,
    connectedSumPDCode, reconnect_crossinglessComponentCount,
    disjointUnion_crossinglessComponentCount]
  omega

/-- Connected-sum bracket identity:
$x \langle K \# K' \rangle = \langle K \rangle \langle K' \rangle$
for any two diagrams `K` (`m ≥ 1`) and `K'` (`k ≥ 1`) spliced along arcs `p` and `q`. -/
theorem shadowBracketAt_connectedSum {m k : ℕ} {R : Type*} [CommSemiring R]
    (K : PDCode m) (K' : PDCode k) (p : Fin (4 * m)) (q : Fin (4 * k)) (x : R) :
    x * shadowBracketAt (connectedSumPDCode K K' p q) x =
      shadowBracketAt K x * shadowBracketAt K' x := by
  rw [shadowBracketAt_def, shadowBracketAt_def, shadowBracketAt_def,
    ← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have hloop := stateLoopCount_connectedSumPDCode K K' p q s₁ s₂
  change x * x ^ (connectedSumPDCode K K' p q).stateLoopCount (Fin.append s₁ s₂) =
    x ^ K.stateLoopCount s₁ * x ^ K'.stateLoopCount s₂
  rw [← pow_succ', hloop, pow_add]

/-- Connected-sum bracket identity in $\mathbb{Z}[x]$:
$x \langle K \# K' \rangle = \langle K \rangle \langle K' \rangle$. -/
theorem shadowBracket_connectedSum {m k : ℕ} (K : PDCode m) (K' : PDCode k)
    (p : Fin (4 * m)) (q : Fin (4 * k)) :
    Polynomial.X * shadowBracket (connectedSumPDCode K K' p q) =
      shadowBracket K * shadowBracket K' :=
  shadowBracketAt_connectedSum K K' p q Polynomial.X

end ConnectedSum

end Papers.arxiv_2508_10410
