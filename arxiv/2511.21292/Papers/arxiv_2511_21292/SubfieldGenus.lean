module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.ZetaDivisibility
public import Papers.arxiv_2511_21292.FullAutFixedField

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Different.Tower
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# Genera and Maximality of Arbitrary Galois Subfields $F^G$

Proves the parameter decomposition $|G| = m \cdot 2^{\alpha + \beta}$ for every subgroup
$G \le \mathrm{Aut}(F / k)$, Hasse–Weil maximality of $F^G$ (via
`FunctionField.kleiman_serre_zetaPolynomial_dvd`), and the closed-form genus formula for $F^G$
(Theorem 4.4 of `arXiv:2511.21292v1`) unconditionally under standard Lean axioms.

## Main declarations

- `IsAbdonTorresCoordinates.subgroupXShiftSet`,
  `IsAbdonTorresCoordinates.subgroupVerticalSet`,
  `IsAbdonTorresCoordinates.card_subgroupVerticalSet_eq_natCard`,
  `IsAbdonTorresCoordinates.natCard_inf_translationAutSubgroup_eq_mul`,
  `IsAbdonTorresCoordinates.exists_fixedField_card_params`:
  structural $2$-power parameter decomposition $|G| = m \cdot 2^{\alpha + \beta}$.
- `IsAbdonTorresCoordinates.isMaximal_fixedField`:
  Hasse–Weil maximality of every Galois subfield $F^G$.
- `IsAbdonTorresCoordinates.int_genus_fixedField_eq`,
  `IsAbdonTorresCoordinates.two_pow_mul_sub_one_le_two_pow_of_lt`,
  `IsAbdonTorresCoordinates.mul_genus_fixedField_eq`,
  `IsAbdonTorresCoordinates.genus_fixedField_eq`,
  `IsAbdonTorresCoordinates.rat_genus_fixedField_eq`:
  Theorem `\label{thm:genus_Gal_subfld}` giving the genus $g(F^G)$.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`), Section 4.1, Theorem `\label{thm:genus_Gal_subfld}` (`L670–675`).

## Formalization Notes

None (note that when $\beta = n - 1$, i.e., $N_0 \le G$, the second factor $2^{n-1} - 2^\beta$
vanishes while $2^n - 2^\alpha (m - 1)$ can be negative in $\mathbb{Z}$, e.g. for
$G = \mathrm{Aut}(F / k)$; whenever $\beta < n - 1$, $2^\alpha (m - 1) \le 2^n$ holds, so both
the integer/rational formulas and the natural-number formula yield $g(F^G)$ unconditionally).
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)

section FiniteFieldRamification

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include h hk

/-! ### 1. Parameter Structure and Maximality of Arbitrary Galois Subfields $F^G$ -/

/-- The horizontal shift parameter set $\{b \in k : \exists c,\; [1, b, c] \in G\}$ of a subgroup
$G \le \mathrm{Aut}(F / k)$. -/
noncomputable def subgroupXShiftSet (G : Subgroup (F ≃ₐ[k] F)) : Finset k :=
  (Set.toFinite {b : k | ∃ (c : k) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)),
    h.autOfTriple hk (one_pow _) hbc ∈ G}).toFinset

@[simp] theorem mem_subgroupXShiftSet {G : Subgroup (F ≃ₐ[k] F)} {b : k} :
    b ∈ h.subgroupXShiftSet hk G ↔
      ∃ (c : k) (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)),
        h.autOfTriple hk (one_pow _) hbc ∈ G := by
  simp [subgroupXShiftSet]

/-- The vertical translation parameter set $\{c \in k : h(c) = 0 \wedge [1, 0, c] \in G\}$ of a
subgroup $G \le \mathrm{Aut}(F / k)$. -/
noncomputable def subgroupVerticalSet (G : Subgroup (F ≃ₐ[k] F)) : Finset k :=
  (Set.toFinite {c : k | ∃ hc : (abdonTorresPoly k n).eval c = 0,
    h.autOfTriple hk (one_pow _) (b := 0) (c := c)
      (by rw [hc, zero_pow (by positivity)]) ∈ G}).toFinset

@[simp] theorem mem_subgroupVerticalSet {G : Subgroup (F ≃ₐ[k] F)} {c : k} :
    c ∈ h.subgroupVerticalSet hk G ↔
      ∃ hc : (abdonTorresPoly k n).eval c = 0,
        h.autOfTriple hk (one_pow _) (b := 0) (c := c)
          (by rw [hc, zero_pow (by positivity)]) ∈ G := by
  simp [subgroupVerticalSet]

/-- The cardinality of `h.subgroupVerticalSet hk G` equals $|G \cap N_0|$. -/
theorem card_subgroupVerticalSet_eq_natCard (G : Subgroup (F ≃ₐ[k] F)) :
    (h.subgroupVerticalSet hk G).card = Nat.card ↥(G ⊓ h.verticalAutSubgroup hk) := by
  classical
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  let f : {c : k // c ∈ h.subgroupVerticalSet hk G} → ↥(G ⊓ h.verticalAutSubgroup hk) :=
    fun u ↦
      let hc := ((h.mem_subgroupVerticalSet hk).mp u.2).1
      ⟨h.autOfTriple hk (one_pow _) (b := 0) (c := u.1)
        (by rw [hc, zero_pow (by positivity)]),
        ((h.mem_subgroupVerticalSet hk).mp u.2).2,
        (h.mem_verticalAutSubgroup_iff hk).mpr ⟨u.1, hc, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ heq ↦ Subtype.ext
        (((h.autOfTriple_inj hk _ _ _ _).mp (congrArg Subtype.val heq)).2.2),
      fun ⟨_, hG, hN₀⟩ ↦ by
        obtain ⟨c, hc, rfl⟩ := (h.mem_verticalAutSubgroup_iff hk).mp hN₀
        exact ⟨⟨c, (h.mem_subgroupVerticalSet hk).mpr ⟨hc, hG⟩⟩, rfl⟩⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective f hf)]

private theorem exists_x_shift_of_mem_translation (u : h.translationAutSubgroup hk) :
    ∃ b : k, (u : F ≃ₐ[k] F) x = x + algebraMap k F b := by
  obtain ⟨b, _, _, hux, _⟩ := (h.mem_translationAutSubgroup_iff_apply hk).mp u.2
  exact ⟨b, hux⟩

private noncomputable def translationXShiftHom :
    h.translationAutSubgroup hk →* Multiplicative k where
  toFun u := Multiplicative.ofAdd (Classical.choose (h.exists_x_shift_of_mem_translation hk u))
  map_one' := by
    have h1 := Classical.choose_spec
      (h.exists_x_shift_of_mem_translation hk (1 : h.translationAutSubgroup hk))
    change x = x + algebraMap k F _ at h1
    have h0 : algebraMap k F (Classical.choose
        (h.exists_x_shift_of_mem_translation hk (1 : h.translationAutSubgroup hk))) = 0 :=
      add_left_cancel ((add_zero x).trans h1).symm
    rw [(algebraMap k F).injective (h0.trans (map_zero _).symm), ofAdd_zero]
  map_mul' u₂ u₁ := by
    set b₂ := Classical.choose (h.exists_x_shift_of_mem_translation hk u₂)
    set b₁ := Classical.choose (h.exists_x_shift_of_mem_translation hk u₁)
    have h₂ : (u₂ : F ≃ₐ[k] F) x = x + algebraMap k F b₂ :=
      Classical.choose_spec (h.exists_x_shift_of_mem_translation hk u₂)
    have h₁ : (u₁ : F ≃ₐ[k] F) x = x + algebraMap k F b₁ :=
      Classical.choose_spec (h.exists_x_shift_of_mem_translation hk u₁)
    have h₃ := Classical.choose_spec (h.exists_x_shift_of_mem_translation hk (u₂ * u₁))
    have hmul : (u₂ * u₁ : h.translationAutSubgroup hk).1 x = x + algebraMap k F (b₂ + b₁) := by
      calc (u₂ * u₁ : h.translationAutSubgroup hk).1 x
          = (u₂ : F ≃ₐ[k] F) ((u₁ : F ≃ₐ[k] F) x) := rfl
        _ = (u₂ : F ≃ₐ[k] F) (x + algebraMap k F b₁) := by rw [h₁]
        _ = (u₂ : F ≃ₐ[k] F) x + algebraMap k F b₁ := by rw [map_add, AlgEquiv.commutes]
        _ = x + algebraMap k F (b₂ + b₁) := by rw [h₂, map_add, add_assoc]
    have h_eq := (algebraMap k F).injective (add_left_cancel (h₃.symm.trans hmul))
    rw [h_eq, ofAdd_add]

private theorem translationXShiftHom_autOfTriple {b c : k}
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.translationXShiftHom hk
      ⟨h.autOfTriple hk (one_pow _) hbc, (h.mem_translationAutSubgroup_iff hk).mpr ⟨b, c, hbc, rfl⟩⟩
      = Multiplicative.ofAdd b := by
  let u : h.translationAutSubgroup hk :=
    ⟨h.autOfTriple hk (one_pow _) hbc, (h.mem_translationAutSubgroup_iff hk).mpr ⟨b, c, hbc, rfl⟩⟩
  have hu := Classical.choose_spec (h.exists_x_shift_of_mem_translation hk u)
  have hx : (u : F ≃ₐ[k] F) x = x + algebraMap k F b := by
    change h.autOfTriple hk (one_pow _) hbc x = _; simp
  have hb := (algebraMap k F).injective (add_left_cancel (hu.symm.trans hx))
  change Multiplicative.ofAdd (Classical.choose (h.exists_x_shift_of_mem_translation hk u)) = _
  rw [hb]

private noncomputable def infTranslationXShiftHom (G : Subgroup (F ≃ₐ[k] F)) :
    ↥(G ⊓ h.translationAutSubgroup hk) →* Multiplicative k :=
  (h.translationXShiftHom hk).comp
    (Subgroup.inclusion (inf_le_right : G ⊓ h.translationAutSubgroup hk ≤ _))

private theorem natCard_range_infTranslationXShiftHom (G : Subgroup (F ≃ₐ[k] F)) :
    Nat.card (h.infTranslationXShiftHom hk G).range = (h.subgroupXShiftSet hk G).card := by
  classical
  let φ := h.infTranslationXShiftHom hk G
  let eR : φ.range → {b : k // b ∈ h.subgroupXShiftSet hk G} := fun y ↦
    ⟨Multiplicative.toAdd y.1, by
      obtain ⟨⟨σ, hG, hN⟩, hy⟩ := y.2
      obtain ⟨b, c, hbc, rfl⟩ := (h.mem_translationAutSubgroup_iff hk).mp hN
      have hφ : φ ⟨h.autOfTriple hk (one_pow _) hbc, hG, hN⟩ = Multiplicative.ofAdd b :=
        h.translationXShiftHom_autOfTriple hk hbc
      rw [← hy, hφ, toAdd_ofAdd, h.mem_subgroupXShiftSet hk]
      exact ⟨c, hbc, hG⟩⟩
  have heR : Function.Bijective eR :=
    ⟨fun _ _ heq ↦ Subtype.ext
        (Multiplicative.toAdd.injective (by simpa [eR] using congrArg Subtype.val heq)),
      fun ⟨b, hb⟩ ↦ by
        obtain ⟨c, hbc, hG⟩ := (h.mem_subgroupXShiftSet hk).mp hb
        have hN := (h.mem_translationAutSubgroup_iff hk).mpr ⟨b, c, hbc, rfl⟩
        refine ⟨⟨Multiplicative.ofAdd b, ⟨⟨_, hG, hN⟩,
          h.translationXShiftHom_autOfTriple hk hbc⟩⟩, Subtype.ext (toAdd_ofAdd b)⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective eR heR), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Exact product decomposition $|G \cap N| = |\mathrm{subgroupXShiftSet}(G)| \cdot
|\mathrm{subgroupVerticalSet}(G)|$. -/
theorem natCard_inf_translationAutSubgroup_eq_mul (G : Subgroup (F ≃ₐ[k] F)) :
    Nat.card ↥(G ⊓ h.translationAutSubgroup hk) =
      (h.subgroupXShiftSet hk G).card * (h.subgroupVerticalSet hk G).card := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  let φ := h.infTranslationXShiftHom hk G
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hquot : Nat.card (↥(G ⊓ h.translationAutSubgroup hk) ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hker : Nat.card φ.ker = Nat.card ↥(G ⊓ h.verticalAutSubgroup hk) := by
    let eK : φ.ker → ↥(G ⊓ h.verticalAutSubgroup hk) := fun u ↦
      ⟨u.1.1, u.1.2.1, by
        obtain ⟨b, c, hbc, heq⟩ := (h.mem_translationAutSubgroup_iff hk).mp u.1.2.2
        have hφ : φ u.1 = Multiplicative.ofAdd b := by
          have : u.1 = ⟨h.autOfTriple hk (one_pow _) hbc,
              heq ▸ u.1.2.1, heq ▸ u.1.2.2⟩ := Subtype.ext heq
          rw [this]; exact h.translationXShiftHom_autOfTriple hk hbc
        have hb0 : b = 0 := by
          have h1 : Multiplicative.ofAdd b = 1 := hφ.symm.trans (MonoidHom.mem_ker.mp u.2)
          exact Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm)
        subst hb0
        exact (h.mem_verticalAutSubgroup_iff hk).mpr
          ⟨c, by simpa [zero_pow (by positivity : 2 ^ n + 1 ≠ 0)] using hbc, heq⟩⟩
    have heK : Function.Bijective eK :=
      ⟨fun _ _ heq ↦ Subtype.ext (Subtype.ext (by simpa [eK] using congrArg Subtype.val heq)),
        fun ⟨_, hG, hN₀⟩ ↦ by
          obtain ⟨c, hc, rfl⟩ := (h.mem_verticalAutSubgroup_iff hk).mp hN₀
          have hN := h.verticalAutSubgroup_le_translationAutSubgroup hk hN₀
          refine ⟨⟨⟨_, hG, hN⟩, MonoidHom.mem_ker.mpr ?_⟩, rfl⟩
          exact (h.translationXShiftHom_autOfTriple hk _).trans ofAdd_zero⟩
    exact Nat.card_congr (Equiv.ofBijective eK heK)
  rw [hlag, hquot, h.natCard_range_infTranslationXShiftHom hk G, hker,
    h.card_subgroupVerticalSet_eq_natCard hk G]

/-- **Structural parameter theorem for subgroups $G \le \mathrm{Aut}(F / k)$**: there exist
$m, \alpha, \beta \in \mathbb{N}$ with $m \mid 2^n + 1$, $\alpha \le 2n$, $\beta \le n - 1$,
$|\mathrm{subgroupXShiftSet}(G)| = 2^\alpha$, $|\mathrm{subgroupVerticalSet}(G)| = 2^\beta$, and
$|G| = m \cdot 2^{\alpha + \beta}$. -/
theorem exists_fixedField_card_params (G : Subgroup (F ≃ₐ[k] F)) :
    ∃ m α β : ℕ, m ∣ 2 ^ n + 1 ∧ α ≤ 2 * n ∧ β ≤ n - 1 ∧
      (h.subgroupXShiftSet hk G).card = 2 ^ α ∧
      (h.subgroupVerticalSet hk G).card = 2 ^ β ∧
      Nat.card G = m * 2 ^ (α + β) := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have hdvd_β : (h.subgroupVerticalSet hk G).card ∣ 2 ^ (n - 1) := by
    rw [h.card_subgroupVerticalSet_eq_natCard hk G, ← h.natCard_verticalAutSubgroup hk,
      ← Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (inf_le_right : G ⊓ h.verticalAutSubgroup hk ≤ _)).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨β, hβ_le, hβ_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_β
  have hdvd_α : (h.subgroupXShiftSet hk G).card ∣ 2 ^ (2 * n) := by
    rw [← h.natCard_range_infTranslationXShiftHom hk G,
      show 2 ^ (2 * n) = Nat.card (Multiplicative k) by
        rw [Nat.card_congr Multiplicative.toAdd, hk, ← pow_mul, mul_comm]]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨α, hα_le, hα_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_α
  let ψ : G →* h.cyclicAutSubgroup hk := (h.autToCyclicHom hk).comp G.subtype
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  have hquot : Nat.card (G ⧸ ψ.ker) = Nat.card ψ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
  have hker : Nat.card ψ.ker = 2 ^ (α + β) := by
    let eK : ψ.ker ≃ ↥(G ⊓ h.translationAutSubgroup hk) :=
      { toFun u := ⟨u.1.1, u.1.2, by
          have hmem : u.1.1 ∈ (h.autToCyclicHom hk).ker := MonoidHom.mem_ker.mp u.2
          rwa [h.ker_autToCyclicHom hk] at hmem⟩
        invFun v := ⟨⟨v.1, v.2.1⟩, MonoidHom.mem_ker.mpr <| by
          have hmem : v.1 ∈ (h.autToCyclicHom hk).ker := by
            rw [h.ker_autToCyclicHom hk]; exact v.2.2
          exact hmem⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr eK, h.natCard_inf_translationAutSubgroup_eq_mul hk G, hα_eq, hβ_eq,
      ← pow_add]
  have hm_dvd : Nat.card ψ.range ∣ 2 ^ n + 1 := by
    rw [← h.natCard_cyclicAutSubgroup hk]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  exact ⟨Nat.card ψ.range, α, β, hm_dvd, hα_le, hβ_le, hα_eq, hβ_eq,
    by rw [hlag, hquot, hker]⟩

/-- **Maximality of $F^G$**: for every subgroup $G \le \mathrm{Aut}(F / k)$ over
$\mathbb{F}_{(2^n)^2}$, the fixed subfield $F^G$ is Hasse–Weil maximal (proved via
`FunctionField.kleiman_serre_zetaPolynomial_dvd`). -/
theorem isMaximal_fixedField (G : Subgroup (F ≃ₐ[k] F)) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    FunctionField.IsMaximal (h.isFunctionField.fixedField G) := by
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  exact FunctionField.isMaximal_fixedField h.isFunctionField h.isIntegrallyClosedIn G
    (h.isMaximal hk)

/-! ### 2. Counting Fixed Affine Places and Computing $g(F^G)$ Under Standard Lean Axioms -/

private theorem differentExponent_fixedField_eq_zero_of_notMem (G : Subgroup (F ≃ₐ[k] F))
    {Q : Place k F} (hQinf : Q ≠ h.inftyPlace) (hQnot : Q ∉ h.affineRationalPlaceFinset hk) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.differentExponent k (IntermediateField.fixedField G) Q = 0 := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  set Z := h.fullAutFixedField
  set E : IntermediateField Z F :=
    IntermediateField.extendScalars (IntermediateField.fixedField_antitone (le_top : G ≤ ⊤))
  have hZ0 : Place.differentExponent k Z Q = 0 :=
    h.differentExponent_fullAutFixedField_eq_zero_of_restrict_ne hk
      (mt (h.eq_inftyPlace_iff_restrict_fullAutFixedField hk).mpr hQinf)
      (fun h1 ↦ hQnot ((h.mem_affineRationalPlaceFinset_iff hk).mpr
        ((h.restrict_fullAutFixedField_eq_finiteRamifiedPlace_iff hk).mp h1)))
  have htow := Place.differentExponent_restrict_add (k₀ := k) (k₁ := k) (k₂ := k)
    (F₀ := Z) (F₁ := E) (F₂ := F) Q
  change Place.differentExponent k Z Q =
      Place.ramificationIdx E Q * Place.differentExponent k Z (Q.restrict k E) +
        Place.differentExponent k E Q at htow
  have heq : Place.differentExponent k E Q =
      Place.differentExponent k (IntermediateField.fixedField G) Q := rfl
  omega

private theorem differentExponent_fixedField_of_mem_affineRationalPlaceFinset
    (G : Subgroup (F ≃ₐ[k] F)) [Fintype G] [DecidableEq G] [DecidableEq (Place k F)]
    {P : Place k F} (hP : P ∈ h.affineRationalPlaceFinset hk) :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Place.differentExponent k (IntermediateField.fixedField G) P =
      ((Finset.univ.erase (1 : G)).filter fun g : G ↦ (g : F ≃ₐ[k] F) • P = P).card := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  have := h.char_two
  obtain ⟨hPdeg, hPne⟩ := (h.mem_affineRationalPlaceFinset_iff hk).mp hP
  set Z := h.fullAutFixedField
  set E : IntermediateField Z F :=
    IntermediateField.extendScalars (IntermediateField.fixedField_antitone (le_top : G ≤ ⊤))
  have hmul := Place.ramificationIdx_restrict_mul (k₁ := k) (F₀ := Z) (F₁ := E) P
  change Place.ramificationIdx Z P =
      Place.ramificationIdx (IntermediateField.fixedField G) P *
        Place.ramificationIdx Z (P.restrict k E) at hmul
  rw [h.ramificationIdx_fullAutFixedField_of_degree_eq_one_of_ne_inftyPlace hk hPdeg hPne] at hmul
  set E₀ := IntermediateField.fixedField G
  have hdvd : Place.ramificationIdx E₀ P ∣ 2 ^ n + 1 := ⟨_, hmul⟩
  have hnot2 : ¬ 2 ∣ Place.ramificationIdx E₀ P := fun h2 ↦ by
    have h2' := dvd_trans h2 hdvd
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    rw [pow_succ] at h2'; omega
  have htame : Place.IsTame k E₀ P :=
    (Place.isTame_iff_not_dvd_ramificationIdx k E₀ P (h.isFunctionField.fixedField G) 2).mpr hnot2
  have he_eq := (Place.ramificationIdx_eq_differentExponent_add_one_iff k E₀ P).mpr htame
  have hrel : Place.relativeDegree k E₀ P = 1 :=
    Nat.eq_one_of_mul_eq_one_left
      ((Place.degree_eq_degree_restrict_mul_relativeDegree k E₀ P).symm.trans hPdeg)
  have hdecomp := Place.card_decompositionSubgroup (k := k) (F := E₀) P
  rw [hrel, mul_one, ← P.stabilizer_eq_decompositionSubgroup] at hdecomp
  set S : Finset G := Finset.univ.filter fun g ↦ (g : F ≃ₐ[k] F) • P = P
  have hstab_card : Nat.card (MulAction.stabilizer (F ≃ₐ[E₀] F) P) = S.card := by
    let f : MulAction.stabilizer (F ≃ₐ[E₀] F) P → {g : G // g ∈ S} := fun τ ↦
      ⟨h.galFixedFieldEquiv hk G τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [h.coe_galFixedFieldEquiv_apply, Place.restrictScalars_smul]
        exact MulAction.mem_stabilizer_iff.mp τ.2⟩⟩
    have hf : Function.Bijective f :=
      ⟨fun _ _ heq ↦ Subtype.ext ((h.galFixedFieldEquiv hk G).injective
          (by simpa [f] using congrArg Subtype.val heq)),
        fun ⟨g, hg⟩ ↦ by
          let τ : F ≃ₐ[E₀] F := (h.galFixedFieldEquiv hk G).symm g
          have hτ : τ • P = P := by
            rw [← Place.restrictScalars_smul E₀ τ, ← h.coe_galFixedFieldEquiv_apply hk G τ,
              MulEquiv.apply_symm_apply]
            exact (Finset.mem_filter.mp hg).2
          exact ⟨⟨τ, MulAction.mem_stabilizer_iff.mpr hτ⟩,
            Subtype.ext (MulEquiv.apply_symm_apply _ g)⟩⟩
    rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  have h1S : (1 : G) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul _ P⟩
  have herase : ((Finset.univ.erase (1 : G)).filter fun g : G ↦ (g : F ≃ₐ[k] F) • P = P) =
      S.erase 1 := by
    ext g
    simp [S]
  rw [herase, Finset.card_erase_of_mem h1S, ← hstab_card, hdecomp]
  dsimp only [E₀] at he_eq
  rw [he_eq]
  exact Nat.add_sub_cancel _ 1

private noncomputable def affineFixCard [DecidableEq (Place k F)] (σ : F ≃ₐ[k] F) : ℕ :=
  ((h.affineRationalPlaceFinset hk).filter fun P ↦ σ • P = P).card

private theorem degree_different_fixedField_eq (G : Subgroup (F ≃ₐ[k] F))
    [Fintype G] [DecidableEq G] [DecidableEq (Place k F)] :
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    Divisor.degree (Divisor.different k F (h.isFunctionField.fixedField G)) =
      (Place.differentExponent k (IntermediateField.fixedField G) h.inftyPlace : ℤ) +
        ∑ g ∈ (Finset.univ : Finset G).erase 1, (h.affineFixCard hk (g : F ≃ₐ[k] F) : ℤ) := by
  dsimp only
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  set E := IntermediateField.fixedField G
  have hE : IsFunctionField k E := h.isFunctionField.fixedField G
  have hdiff_eq : Divisor.different k F hE =
      (Place.differentExponent k E h.inftyPlace : ℤ) • WeilDivisor.ofPoint h.inftyPlace +
        ∑ P ∈ h.affineRationalPlaceFinset hk,
          (Place.differentExponent k E P : ℤ) • WeilDivisor.ofPoint P := by
    refine WeilDivisor.ext fun Q ↦ ?_
    rw [Divisor.coeff_different, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      coeff_finset_sum_weilDivisor]
    by_cases hQinf : Q = h.inftyPlace
    · subst hQinf
      rw [WeilDivisor.coeff_ofPoint_self, mul_one,
        Finset.sum_eq_zero fun P hP ↦ by
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
            ((h.mem_affineRationalPlaceFinset_iff hk).mp hP).2.symm, mul_zero],
        add_zero]
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQinf, mul_zero, zero_add]
      by_cases hQaff : Q ∈ h.affineRationalPlaceFinset hk
      · rw [Finset.sum_eq_single Q
          (fun P _ hPQ ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ.symm,
            mul_zero])
          (fun hnot ↦ absurd hQaff hnot),
          WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
      · rw [Finset.sum_eq_zero fun P hP ↦ by
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne
              (fun (hQP : Q = P) ↦ hQaff (hQP ▸ hP)), mul_zero],
          h.differentExponent_fixedField_eq_zero_of_notMem hk G hQinf hQaff, Nat.cast_zero]
  rw [hdiff_eq, map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace,
    Nat.cast_one, mul_one, map_sum]
  congr 1
  have hsum_nat :
      ∑ P ∈ h.affineRationalPlaceFinset hk, Place.differentExponent k E P =
        ∑ g ∈ (Finset.univ : Finset G).erase 1, h.affineFixCard hk (g : F ≃ₐ[k] F) := by
    have hP_eq : ∀ P ∈ h.affineRationalPlaceFinset hk,
        Place.differentExponent k E P =
          ∑ g ∈ (Finset.univ : Finset G).erase 1, if (g : F ≃ₐ[k] F) • P = P then 1 else 0 := by
      intro P hP
      rw [h.differentExponent_fixedField_of_mem_affineRationalPlaceFinset hk G hP,
        Finset.sum_boole]
      simp
    rw [Finset.sum_congr rfl hP_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_boole]; rfl
  calc ∑ P ∈ h.affineRationalPlaceFinset hk,
          Divisor.degree ((Place.differentExponent k E P : ℤ) • WeilDivisor.ofPoint P)
      = ∑ P ∈ h.affineRationalPlaceFinset hk, (Place.differentExponent k E P : ℤ) :=
        Finset.sum_congr rfl fun P hP ↦ by
          rw [Divisor.degree_zsmul, Divisor.degree_ofPoint,
            ((h.mem_affineRationalPlaceFinset_iff hk).mp hP).1, Nat.cast_one, mul_one]
    _ = ((∑ P ∈ h.affineRationalPlaceFinset hk, Place.differentExponent k E P : ℕ) : ℤ) :=
        (Nat.cast_sum _ _).symm
    _ = ∑ g ∈ (Finset.univ : Finset G).erase 1, (h.affineFixCard hk (g : F ≃ₐ[k] F) : ℤ) := by
        rw [hsum_nat, Nat.cast_sum]

private theorem affineFixCard_conj [DecidableEq (Place k F)] (τ σ : F ≃ₐ[k] F) :
    h.affineFixCard hk (τ * σ * τ⁻¹) = h.affineFixCard hk σ := by
  dsimp only [affineFixCard]
  refine Finset.card_bij (fun P _ ↦ τ⁻¹ • P)
    (fun P hP ↦ by
      obtain ⟨hmem, hfix⟩ := Finset.mem_filter.mp hP
      obtain ⟨hdeg, hne⟩ := (h.mem_affineRationalPlaceFinset_iff hk).mp hmem
      refine Finset.mem_filter.mpr ⟨(h.mem_affineRationalPlaceFinset_iff hk).mpr
        ⟨by rw [Place.degree_smul, hdeg], fun heq ↦ hne ?_⟩, ?_⟩
      · calc P = τ • (τ⁻¹ • P) := (smul_inv_smul τ P).symm
          _ = τ • h.inftyPlace := by rw [heq]
          _ = h.inftyPlace := h.smul_inftyPlace hk τ
      · calc σ • (τ⁻¹ • P) = τ⁻¹ • ((τ * σ * τ⁻¹) • P) := by
              rw [mul_smul, mul_smul, inv_smul_smul]
          _ = τ⁻¹ • P := by rw [hfix])
    (fun P₁ _ P₂ _ heq ↦ by
      calc P₁ = τ • (τ⁻¹ • P₁) := (smul_inv_smul τ P₁).symm
        _ = τ • (τ⁻¹ • P₂) := by rw [heq]
        _ = P₂ := smul_inv_smul τ P₂)
    (fun Q hQ ↦ by
      obtain ⟨hmem, hfix⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hdeg, hne⟩ := (h.mem_affineRationalPlaceFinset_iff hk).mp hmem
      refine ⟨τ • Q, Finset.mem_filter.mpr ⟨(h.mem_affineRationalPlaceFinset_iff hk).mpr
        ⟨by rw [Place.degree_smul, hdeg], fun heq ↦ hne ?_⟩, ?_⟩, inv_smul_smul τ Q⟩
      · calc Q = τ⁻¹ • (τ • Q) := (inv_smul_smul τ Q).symm
          _ = τ⁻¹ • h.inftyPlace := by rw [heq]
          _ = h.inftyPlace := h.smul_inftyPlace hk τ⁻¹
      · rw [mul_smul, mul_smul, inv_smul_smul, hfix])

private theorem affineFixCard_of_mem_translationAutSubgroup [DecidableEq (Place k F)]
    {σ : F ≃ₐ[k] F} (hσ : σ ∈ h.translationAutSubgroup hk) (hne : σ ≠ 1) :
    h.affineFixCard hk σ = 0 := by
  dsimp only [affineFixCard]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP hfix
  obtain ⟨hdeg, hPne⟩ := (h.mem_affineRationalPlaceFinset_iff hk).mp hP
  obtain ⟨_, -, huniq⟩ := h.existsUnique_mem_translationAutSubgroup_smul_eq hk hdeg hPne hdeg hPne
  have heq : (⟨σ, hσ⟩ : h.translationAutSubgroup hk) = 1 :=
    (huniq ⟨σ, hσ⟩ hfix).trans (huniq 1 (one_smul _ P)).symm
  exact hne (congrArg Subtype.val heq)

private theorem affineFixCard_cyclic_mul_vertical [DecidableEq (Place k F)] [DecidableEq k]
    {a c : k} (ha : a ^ (2 ^ n + 1) = 1) (ha1 : a ≠ 1) (hc : (abdonTorresPoly k n).eval c = 0) :
    h.affineFixCard hk (h.autOfTriple hk ha (b := 0) (c := c)
      (by rw [hc, zero_pow (by positivity)])) = if c = 0 then 2 ^ (n - 1) else 0 := by
  have := h.char_two
  let _ : Fintype k := Fintype.ofFinite k
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by positivity)] at ha; exact zero_ne_one ha
  set σ := h.autOfTriple hk ha (b := 0) (c := c) (by rw [hc, zero_pow (by positivity)])
  split_ifs with hc0
  · dsimp only [affineFixCard]
    have hcard_zero := card_abdonTorresZeroSet h.one_le hk
    rw [← hcard_zero]
    refine (Finset.card_bij
      (fun v hv ↦ h.affinePlace (a := 0) (b := v)
        (by rw [mem_abdonTorresZeroSet.mp hv, zero_pow (by positivity)]))
      (fun v hv ↦ by
        refine Finset.mem_filter.mpr ⟨(h.mem_affineRationalPlaceFinset_iff hk).mpr
          ⟨h.degree_affinePlace hk _, h.affinePlace_ne_inftyPlace _⟩, ?_⟩
        dsimp only [σ]
        rw [h.autOfTriple_smul_affinePlace, h.affinePlace_inj]
        simp [hc0, zero_pow (Nat.two_pow_pos n).ne'])
      (fun v₁ _ v₂ _ heq ↦ ((h.affinePlace_inj _ _).mp heq).2)
      (fun P hP ↦ ?_)).symm
    obtain ⟨hmem, hfix⟩ := Finset.mem_filter.mp hP
    obtain ⟨hdeg, hne⟩ := (h.mem_affineRationalPlaceFinset_iff hk).mp hmem
    obtain ⟨u, v, huv, rfl⟩ := (h.eq_inftyPlace_or_exists_affinePlace hk hdeg).resolve_left hne
    dsimp only [σ] at hfix
    rw [h.autOfTriple_smul_affinePlace, h.affinePlace_inj] at hfix
    have hu0 : u = 0 := by
      have h1 := hfix.1
      rw [add_zero] at h1
      by_contra hu_ne
      have ha_inv1 : a⁻¹ = 1 := mul_right_cancel₀ hu_ne (h1.trans (one_mul u).symm)
      exact ha1 (inv_eq_one.mp ha_inv1)
    subst hu0
    exact ⟨v, mem_abdonTorresZeroSet.mpr (by rwa [zero_pow (by positivity)] at huv), rfl⟩
  · dsimp only [affineFixCard]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP hfix
    obtain ⟨hdeg, hne⟩ := (h.mem_affineRationalPlaceFinset_iff hk).mp hP
    obtain ⟨u, v, huv, rfl⟩ := (h.eq_inftyPlace_or_exists_affinePlace hk hdeg).resolve_left hne
    dsimp only [σ] at hfix
    rw [h.autOfTriple_smul_affinePlace, h.affinePlace_inj] at hfix
    have hv_eq : v + c ^ (2 ^ n) = v := by simpa [zero_pow (Nat.two_pow_pos n).ne'] using hfix.2
    have hc_pow0 : c ^ (2 ^ n) = 0 := add_left_cancel (hv_eq.trans (add_zero v).symm)
    exact hc0 (eq_zero_of_pow_eq_zero hc_pow0)

private theorem exists_conj_cyclic_mul_pow_of_notMem_translation {g : F ≃ₐ[k] F}
    (hg : g ∉ h.translationAutSubgroup hk) :
    ∃ (a : k) (ha : a ^ (2 ^ n + 1) = 1), a ≠ 1 ∧ ∃ τ : F ≃ₐ[k] F,
      g ^ (2 ^ n + 1) ∈ h.verticalAutSubgroup hk ∧
      g = (τ * h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n) * τ⁻¹) *
        g ^ (2 ^ n + 1) := by
  have := h.char_two; have := h.charP_top
  obtain ⟨a, b, c, ha, hbc, rfl⟩ := h.exists_autOfTriple hk g
  have ha1 : a ≠ 1 := fun ha_eq ↦ hg <| by
    subst ha_eq; exact (h.mem_translationAutSubgroup_iff hk).mpr ⟨b, c, hbc, rfl⟩
  have ha_add1 : a + 1 ≠ 0 := fun h0 ↦ ha1 (CharTwo.add_eq_zero.mp h0)
  set u₀ : k := b * (a + 1)⁻¹
  obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp
    (by rw [card_abdonTorresFiber_pow h.one_le hk u₀]; positivity)
  have hd := mem_abdonTorresFiber.mp hd_mem
  set τ := h.autOfTriple hk (one_pow _) hd
  set σa := h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n)
  set γ := τ * σa * τ⁻¹
  have hγ_x : γ x = algebraMap k F a * x + algebraMap k F b := by
    change τ (σa (τ.symm x)) = _
    rw [h.autOfTriple_symm_apply_x, inv_one, one_mul, map_add, AlgEquiv.commutes]
    simp only [σa, τ, map_add, h.autOfTriple_apply_x, map_mul, AlgEquiv.commutes, map_zero,
      add_zero, map_one, one_mul]
    have hu₀ : (a + 1) * u₀ = b := by
      dsimp only [u₀]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ ha_add1, mul_one]
    calc algebraMap k F a * (x + algebraMap k F u₀) + algebraMap k F u₀
        = algebraMap k F a * x + (algebraMap k F a + 1) * algebraMap k F u₀ := by ring
      _ = algebraMap k F a * x + (algebraMap k F a + algebraMap k F 1) * algebraMap k F u₀ := by
            rw [map_one]
      _ = algebraMap k F a * x + algebraMap k F ((a + 1) * u₀) := by
            rw [← map_add, ← map_mul]
      _ = algebraMap k F a * x + algebraMap k F b := by rw [hu₀]
  set z : F ≃ₐ[k] F := γ⁻¹ * h.autOfTriple hk ha hbc
  have hz_x : z x = x := by
    change γ.symm (h.autOfTriple hk ha hbc x) = x
    rw [h.autOfTriple_apply_x, ← hγ_x]
    exact γ.symm_apply_apply x
  have hz_mem : z ∈ h.verticalAutSubgroup hk := by
    rw [h.verticalAutSubgroup_eq_fixingSubgroup hk, IntermediateField.mem_fixingSubgroup_iff]
    let L : IntermediateField k F :=
      { carrier := {w | z w = w}
        mul_mem' := fun hw₁ hw₂ ↦ by dsimp at *; rw [map_mul, hw₁, hw₂]
        add_mem' := fun hw₁ hw₂ ↦ by dsimp at *; rw [map_add, hw₁, hw₂]
        algebraMap_mem' := z.commutes
        inv_mem' := fun _ hw ↦ by dsimp at *; rw [map_inv₀, hw] }
    have hL : k⟮x⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr hz_x
    exact fun w hw ↦ hL hw
  have hg_eq : h.autOfTriple hk ha hbc = γ * z := by dsimp only [z]; group
  have hcomm : Commute γ z := (h.mul_comm_of_mem_verticalAutSubgroup_aut hk hz_mem γ)
  have hσa_pow : σa ^ (2 ^ n + 1) = 1 := by
    have hpow_x : ∀ m : ℕ, (σa ^ m) x = algebraMap k F (a ^ m) * x := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes]
          simp only [σa, h.autOfTriple_apply_x, map_zero, add_zero]
          rw [← mul_assoc, ← map_mul, pow_succ]
    have hpow_y : ∀ m : ℕ, (σa ^ m) y = y := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih]
          simp [σa, h.autOfTriple_apply_y, zero_pow (Nat.two_pow_pos n).ne']
    refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
    rintro w (rfl | rfl)
    · rw [hpow_x, ha, map_one, one_mul, AlgEquiv.one_apply]
    · rw [hpow_y, AlgEquiv.one_apply]
  have hγ_pow : γ ^ (2 ^ n + 1) = 1 := by
    have hconj_pow : ∀ m : ℕ, γ ^ m = τ * σa ^ m * τ⁻¹ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, pow_succ]; dsimp only [γ]; group
    rw [hconj_pow, hσa_pow, mul_one, mul_inv_cancel]
  have hz_pow : z ^ (2 ^ n + 1) = z := by
    have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
      rw [Nat.add_sub_cancel, pow_succ]
    rw [h2, pow_add, pow_one, mul_comm (2 ^ (n - 1)) 2, pow_mul,
      h.sq_eq_one_of_mem_verticalAutSubgroup hk hz_mem, one_pow, one_mul]
  have hg_pow : (h.autOfTriple hk ha hbc) ^ (2 ^ n + 1) = z := by
    rw [hg_eq, hcomm.mul_pow, hγ_pow, hz_pow, one_mul]
  exact ⟨a, ha, ha1, τ, hg_pow ▸ hz_mem, hg_pow ▸ hg_eq⟩

private theorem sum_affineFixCard_fixedField (G : Subgroup (F ≃ₐ[k] F))
    [Fintype G] [DecidableEq G] [DecidableEq (Place k F)]
    {m α β : ℕ} (hα : (h.subgroupXShiftSet hk G).card = 2 ^ α)
    (hβ : (h.subgroupVerticalSet hk G).card = 2 ^ β)
    (hG : Nat.card G = m * 2 ^ (α + β)) :
    ∑ g ∈ (Finset.univ : Finset G).erase 1, h.affineFixCard hk (g : F ≃ₐ[k] F) =
      (m - 1) * 2 ^ α * 2 ^ (n - 1) := by
  classical
  set H₀ : Subgroup G := (G ⊓ h.verticalAutSubgroup hk).subgroupOf G
  set H₁ : Subgroup G := (G ⊓ h.translationAutSubgroup hk).subgroupOf G
  have hH₀_le : H₀ ≤ H₁ := Subgroup.subgroupOf_mono G
    (inf_le_inf_left G (h.verticalAutSubgroup_le_translationAutSubgroup hk))
  have hH₀_norm : H₀.Normal :=
    ⟨fun z hz g ↦ by
      rw [Subgroup.mem_subgroupOf] at hz ⊢
      have hcomm : (g : F ≃ₐ[k] F) * (z : F ≃ₐ[k] F) * (g : F ≃ₐ[k] F)⁻¹ = (z : F ≃ₐ[k] F) := by
        rw [h.mul_comm_of_mem_verticalAutSubgroup_aut hk hz.2 (g : F ≃ₐ[k] F), mul_inv_cancel_right]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hcomm]
      exact hz⟩
  let f : G → ℕ := fun g ↦ if g = 1 then 0 else h.affineFixCard hk (g : F ≃ₐ[k] F)
  have hsum_f :
      ∑ g ∈ (Finset.univ : Finset G).erase 1, h.affineFixCard hk (g : F ≃ₐ[k] F) =
        ∑ g : G, f g := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
    simp only [f, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hne := Finset.ne_of_mem_erase hg
    simp [hne]
  rw [hsum_f, ← Finset.sum_fiberwise_of_maps_to
    (g := (QuotientGroup.mk : G → G ⧸ H₀)) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib_card : ∀ q : G ⧸ H₀,
      (Finset.univ.filter fun g : G ↦ (g : G ⧸ H₀) = q).card = 2 ^ β := fun q ↦ by
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    have hcard_H₀ : Fintype.card H₀ = 2 ^ β := by
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : G ⊓ _ ≤ G)).toEquiv,
        ← h.card_subgroupVerticalSet_eq_natCard hk G, hβ]
    rw [← hcard_H₀, ← Finset.card_univ]
    refine (Finset.card_bij (fun z _ ↦ g₀ * z.1)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact inv_mem z.2⟩)
      (fun z₁ _ z₂ _ heq ↦ Subtype.ext (mul_left_cancel heq))
      (fun g hg ↦ ⟨⟨g₀⁻¹ * g, QuotientGroup.eq.mp (Finset.mem_filter.mp hg).2.symm⟩,
        Finset.mem_univ _, mul_inv_cancel_left g₀ g⟩)).symm
  set Q₁ : Finset (G ⧸ H₀) :=
    Finset.univ.filter fun q ↦ ∃ g ∈ H₁, (g : G ⧸ H₀) = q
  have hcoset_in : ∀ q ∈ Q₁,
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ (g : G ⧸ H₀) = q), f g = 0 := by
    intro q hq
    obtain ⟨g₀, hg₀H₁, rfl⟩ := (Finset.mem_filter.mp hq).2
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hg_rel : g₀⁻¹ * g ∈ H₀ := QuotientGroup.eq.mp (Finset.mem_filter.mp hg).2.symm
    have hgH₁ : g ∈ H₁ := by
      rw [← mul_inv_cancel_left g₀ g]
      exact mul_mem hg₀H₁ (hH₀_le hg_rel)
    dsimp only [f]
    split_ifs with hg1
    · rfl
    · exact h.affineFixCard_of_mem_translationAutSubgroup hk
        (Subgroup.mem_subgroupOf.mp hgH₁).2 (fun h1 ↦ hg1 (Subtype.ext h1))
  have hcoset_out : ∀ q ∈ (Finset.univ : Finset (G ⧸ H₀)) \ Q₁,
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ (g : G ⧸ H₀) = q), f g = 2 ^ (n - 1) := by
    intro q hq
    have hq_not : ¬ ∃ g ∈ H₁, (g : G ⧸ H₀) = q :=
      fun hex ↦ (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    have hg₀_notN : (g₀ : F ≃ₐ[k] F) ∉ h.translationAutSubgroup hk := fun hN ↦
      hq_not ⟨g₀, Subgroup.mem_subgroupOf.mpr ⟨g₀.2, hN⟩, rfl⟩
    obtain ⟨a, ha, ha1, τ, hpow_N₀, hg₀_eq⟩ :=
      h.exists_conj_cyclic_mul_pow_of_notMem_translation hk hg₀_notN
    let z₀ : G := ⟨(g₀ : F ≃ₐ[k] F) ^ (2 ^ n + 1), pow_mem g₀.2 _⟩
    have hz₀H₀ : z₀ ∈ H₀ := Subgroup.mem_subgroupOf.mpr ⟨z₀.2, hpow_N₀⟩
    let g₁ : G := g₀ * z₀⁻¹
    have hg₁_q : (g₁ : G ⧸ H₀) = (g₀ : G ⧸ H₀) :=
      QuotientGroup.eq.mpr (by
        dsimp only [g₁]
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
        exact hz₀H₀)
    have hg₁_coe : (g₁ : F ≃ₐ[k] F) =
        τ * h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n) * τ⁻¹ := by
      change (g₀ : F ≃ₐ[k] F) * ((g₀ : F ≃ₐ[k] F) ^ (2 ^ n + 1))⁻¹ = _
      conv_lhs => arg 1; rw [hg₀_eq]
      exact mul_inv_cancel_right _ _
    have hbij :
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ (g : G ⧸ H₀) = (g₀ : G ⧸ H₀)), f g =
          ∑ z : H₀, f (g₁ * z.1) := by
      have hinj : Function.Injective (fun z : H₀ ↦ g₁ * z.1) := fun _ _ heq ↦
        Subtype.ext (mul_left_cancel heq)
      have hfilt_eq : Finset.univ.filter (fun g : G ↦ (g : G ⧸ H₀) = (g₀ : G ⧸ H₀)) =
          (Finset.univ : Finset H₀).image (fun z : H₀ ↦ g₁ * z.1) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hg ↦ ⟨⟨g₁⁻¹ * g, QuotientGroup.eq.mp ?_⟩, mul_inv_cancel_left g₁ g⟩, ?_⟩
        · rw [hg₁_q]; exact hg.symm
        · rintro ⟨z, rfl⟩
          rw [← hg₁_q, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          exact inv_mem z.2
      rw [hfilt_eq, Finset.sum_image fun _ _ _ _ heq ↦ hinj heq]
    rw [hbij]
    have hterm_z : ∀ z : H₀, f (g₁ * z.1) = if z = 1 then 2 ^ (n - 1) else 0 := fun z ↦ by
      have hgz_ne1 : g₁ * z.1 ≠ 1 := fun h1 ↦ hq_not ⟨1, one_mem H₁, by
        rw [← h1, ← hg₁_q, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact inv_mem z.2⟩
      have hf_eq : f (g₁ * z.1) = h.affineFixCard hk ((g₁ * z.1 : G) : F ≃ₐ[k] F) := by
        dsimp only [f]; split_ifs with h1 <;> [exact absurd h1 hgz_ne1; rfl]
      rw [hf_eq, Subgroup.coe_mul, hg₁_coe]
      have hzN₀ : ((z : G) : F ≃ₐ[k] F) ∈ h.verticalAutSubgroup hk :=
        (Subgroup.mem_subgroupOf.mp z.2).2
      obtain ⟨c, hc, hzc⟩ := (h.mem_verticalAutSubgroup_iff hk).mp hzN₀
      have hcomm_τ : τ⁻¹ * ((z : G) : F ≃ₐ[k] F) = ((z : G) : F ≃ₐ[k] F) * τ⁻¹ :=
        h.mul_comm_of_mem_verticalAutSubgroup_aut hk hzN₀ τ⁻¹
      have hconj_eq :
          τ * h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n) * τ⁻¹ *
              ((z : G) : F ≃ₐ[k] F) =
            τ * (h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n) *
              ((z : G) : F ≃ₐ[k] F)) * τ⁻¹ := by
        rw [mul_assoc (τ * _), hcomm_τ, ← mul_assoc, mul_assoc τ]
      have hprod_eq :
          h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n) * ((z : G) : F ≃ₐ[k] F) =
            h.autOfTriple hk ha (b := 0) (c := c) (by rw [hc, zero_pow (by positivity)]) := by
        rw [hzc, h.autOfTriple_mul, h.autOfTriple_inj]
        simp [zero_pow (Nat.two_pow_pos n).ne']
      rw [hconj_eq, h.affineFixCard_conj hk, hprod_eq,
        h.affineFixCard_cyclic_mul_vertical hk ha ha1 hc]
      have hz1_iff : z = 1 ↔ c = 0 := by
        refine ⟨fun hz1 ↦ ?_, fun hc0 ↦ ?_⟩
        · have h1 : ((z : G) : F ≃ₐ[k] F) = 1 := by rw [hz1]; rfl
          rw [hzc, ← h.autOfTriple_one hk (one_pow _)
            (eval_abdonTorresPoly_zero_eq_zero_pow k n), h.autOfTriple_inj] at h1
          exact h1.2.2
        · subst hc0
          exact Subtype.ext (Subtype.ext (hzc.trans (h.autOfTriple_one hk _ _)))
      by_cases hc0 : c = 0 <;> simp [hz1_iff, hc0]
    have hsum_z : (∑ z : H₀, f (g₁ * z.1)) = ∑ z : H₀, if z = 1 then 2 ^ (n - 1) else 0 :=
      Finset.sum_congr rfl fun z _ ↦ hterm_z z
    rw [hsum_z, Finset.sum_ite_eq']
    simp
  have hcard_quot : Fintype.card (G ⧸ H₀) = m * 2 ^ α := by
    have hmaps₀ : ∀ g ∈ (Finset.univ : Finset G), (QuotientGroup.mk g : G ⧸ H₀) ∈ Finset.univ :=
      fun _ _ ↦ Finset.mem_univ _
    have hfib_mk : ∀ q ∈ (Finset.univ : Finset (G ⧸ H₀)),
        ((Finset.univ : Finset G).filter fun g ↦ QuotientGroup.mk g = q).card = 2 ^ β :=
      fun q _ ↦ hfib_card q
    have htot : Fintype.card G = Fintype.card (G ⧸ H₀) * 2 ^ β := by
      calc Fintype.card G
          = (Finset.univ : Finset G).card := (Finset.card_univ).symm
        _ = ∑ q ∈ (Finset.univ : Finset (G ⧸ H₀)),
              ((Finset.univ : Finset G).filter fun g ↦ QuotientGroup.mk g = q).card :=
            Finset.card_eq_sum_card_fiberwise hmaps₀
        _ = ∑ _q ∈ (Finset.univ : Finset (G ⧸ H₀)), 2 ^ β :=
            Finset.sum_congr rfl hfib_mk
        _ = Fintype.card (G ⧸ H₀) * 2 ^ β := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hG, pow_add, ← mul_assoc] at htot
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos β) htot.symm
  have hcard_Q₁ : Q₁.card = 2 ^ α := by
    set S₁ : Finset G := Finset.univ.filter (· ∈ H₁)
    have hS₁_card : S₁.card = 2 ^ (α + β) := by
      have heq_card : S₁.card = Nat.card ↥(G ⊓ h.translationAutSubgroup hk) := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        refine Nat.card_congr
          { toFun u := ⟨u.1.1, (Subgroup.mem_subgroupOf.mp (Finset.mem_filter.mp u.2).2)⟩
            invFun v := ⟨⟨v.1, v.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Subgroup.mem_subgroupOf.mpr v.2⟩⟩
            left_inv _ := rfl
            right_inv _ := rfl }
      rw [heq_card, h.natCard_inf_translationAutSubgroup_eq_mul hk G, hα, hβ, ← pow_add]
    have hmaps : ∀ g ∈ S₁, (g : G ⧸ H₀) ∈ Q₁ := fun g hg ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, (Finset.mem_filter.mp hg).2, rfl⟩⟩
    have hfib_S₁ : ∀ q ∈ Q₁, (S₁.filter fun g : G ↦ (g : G ⧸ H₀) = q).card = 2 ^ β := by
      intro q hq
      obtain ⟨g₀, hg₀H₁, rfl⟩ := (Finset.mem_filter.mp hq).2
      have hsub_eq : (S₁.filter fun g : G ↦ (g : G ⧸ H₀) = (g₀ : G ⧸ H₀)) =
          (Finset.univ.filter fun g : G ↦ (g : G ⧸ H₀) = (g₀ : G ⧸ H₀)) := by
        ext g
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨And.right, fun hrel ↦ ⟨?_, hrel⟩⟩
        rw [← mul_inv_cancel_left g₀ g]
        exact mul_mem hg₀H₁ (hH₀_le (QuotientGroup.eq.mp hrel.symm))
      rw [hsub_eq, hfib_card]
    have htot₁ : S₁.card = Q₁.card * 2 ^ β := by
      calc S₁.card
          = ∑ q ∈ Q₁, (S₁.filter fun g : G ↦ (g : G ⧸ H₀) = q).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ = ∑ _q ∈ Q₁, 2 ^ β := Finset.sum_congr rfl hfib_S₁
        _ = Q₁.card * 2 ^ β := by rw [Finset.sum_const, smul_eq_mul]
    rw [hS₁_card, pow_add] at htot₁
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos β) htot₁.symm
  have hQ₁_sub : Q₁ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hQ₁_sub, Finset.sum_eq_zero hcoset_in, add_zero,
    Finset.sum_congr rfl hcoset_out, Finset.sum_const, Finset.card_sdiff_of_subset hQ₁_sub,
    Finset.card_univ, hcard_quot, hcard_Q₁, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · calc (m * 2 ^ α - 2 ^ α) * 2 ^ (n - 1)
        = ((m - 1) * 2 ^ α) * 2 ^ (n - 1) := by rw [Nat.sub_one_mul]
      _ = (m - 1) * 2 ^ α * 2 ^ (n - 1) := rfl

/-- **Cleared-denominator integer genus identity for $F^G$** (under standard Lean axioms): for any
subgroup $G \le \mathrm{Aut}(F / k)$ with $|\mathrm{subgroupXShiftSet}(G)| = 2^\alpha$,
$|\mathrm{subgroupVerticalSet}(G)| = 2^\beta$, and $|G| = m \cdot 2^{\alpha + \beta}$,
$2^{\alpha + \beta + 1} m \, g(F^G) = (2^n - 2^\alpha (m - 1))(2^{n-1} - 2^\beta)$ in
$\mathbb{Z}$. -/
theorem int_genus_fixedField_eq (G : Subgroup (F ≃ₐ[k] F)) {m α β : ℕ}
    (hα : (h.subgroupXShiftSet hk G).card = 2 ^ α)
    (hβ : (h.subgroupVerticalSet hk G).card = 2 ^ β)
    (hG : Nat.card G = m * 2 ^ (α + β)) :
    (2 ^ (α + β + 1) * (m : ℤ)) * (genus k (IntermediateField.fixedField G) : ℤ) =
      ((2 ^ n : ℤ) - (2 ^ α : ℤ) * ((m : ℤ) - 1)) * ((2 ^ (n - 1) : ℤ) - (2 ^ β : ℤ)) := by
  classical
  let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
  let _ : Fintype G := Fintype.ofFinite G
  set E := IntermediateField.fixedField G
  have hE : IsFunctionField k E := h.isFunctionField.fixedField G
  have hexE : IsIntegrallyClosedIn k E :=
    FunctionField.isIntegrallyClosedIn_fixedField h.isIntegrallyClosedIn G
  have hH := hurwitz_genus_formula hE h.isFunctionField hexE h.isIntegrallyClosedIn
  rw [Module.finrank_self, Nat.cast_one, one_mul, h.finrank_fixedField_eq_natCard hk G,
    h.degree_different_fixedField_eq hk G, h.differentExponent_fixedField_inftyPlace hk G,
    ← Nat.cast_sum, h.sum_affineFixCard_fixedField hk G hα hβ hG,
    h.natCard_inf_translationAutSubgroup_eq_mul hk G,
    ← h.card_subgroupVerticalSet_eq_natCard hk G, hG, hα, hβ] at hH
  have hm_pos : 1 ≤ m := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    rw [hG] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hgF := h.four_mul_genus_eq
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  have hgenF : (genus k F : ℤ) = (2 ^ (n - 1) : ℤ) * ((2 ^ (n - 1) : ℤ) - 1) := by
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.two_pow_pos _
    rw [h2n] at hgF
    zify [h1, show 2 ≤ 2 * 2 ^ (n - 1) by omega] at hgF
    linarith
  rw [hgenF] at hH
  have hpos_mG : 1 ≤ m * 2 ^ (α + β) := by
    have := Nat.two_pow_pos (α + β); nlinarith
  have hpos_2ab : 1 ≤ 2 ^ α * 2 ^ β := by
    have := Nat.two_pow_pos α; have := Nat.two_pow_pos β; nlinarith
  have hpos_2b : 1 ≤ 2 ^ β := Nat.two_pow_pos β
  zify [hm_pos, hpos_mG, hpos_2ab, hpos_2b] at hH
  have hpow_ab : (2 : ℤ) ^ (α + β) = (2 : ℤ) ^ α * (2 : ℤ) ^ β := pow_add 2 α β
  have hpow_ab1 : (2 : ℤ) ^ (α + β + 1) = 2 * ((2 : ℤ) ^ α * (2 : ℤ) ^ β) := by
    rw [pow_succ, hpow_ab]; ring
  have h2n_z : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by exact_mod_cast h2n
  have hpow_sq : (2 : ℤ) ^ ((n - 1) * 2) = ((2 : ℤ) ^ (n - 1)) ^ 2 := by rw [pow_mul]
  rw [hpow_ab] at hH
  rw [hpow_ab1, h2n_z]
  rw [h2n_z] at hH
  set A : ℤ := 2 ^ α
  set B : ℤ := 2 ^ β
  set C : ℤ := 2 ^ (n - 1)
  have hH' : 2 * (C * (C - 1)) - 2 =
      (m : ℤ) * (A * B) * (2 * (genus k E : ℤ) - 2) +
        1 * ((m : ℤ) * (A * B) - 1 + (A * B - 1) + 2 * C * (B - 1) +
          ((m : ℤ) - 1) * A * C) := hH
  linear_combination -hH'

/-- Whenever $\beta < n - 1$, $2^\alpha (m - 1) \le 2^n$, ensuring that natural-number subtraction
in $(2^n - 2^\alpha (m - 1))(2^{n-1} - 2^\beta)$ never truncates. -/
theorem two_pow_mul_sub_one_le_two_pow_of_lt (G : Subgroup (F ≃ₐ[k] F)) {m α β : ℕ}
    (hα : (h.subgroupXShiftSet hk G).card = 2 ^ α)
    (hβ : (h.subgroupVerticalSet hk G).card = 2 ^ β)
    (hG : Nat.card G = m * 2 ^ (α + β)) (hβ_lt : β < n - 1) :
    2 ^ α * (m - 1) ≤ 2 ^ n := by
  have hint := h.int_genus_fixedField_eq hk G hα hβ hG
  have hm_pos : 1 ≤ m := by
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    have hpos : 0 < Nat.card G := Nat.card_pos
    rw [hG] at hpos; exact Nat.pos_of_mul_pos_right hpos
  have hβ_pow : (2 ^ β : ℤ) < (2 ^ (n - 1) : ℤ) :=
    Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by decide) hβ_lt)
  have hlhs_nn : 0 ≤ (2 ^ (α + β + 1) * (m : ℤ)) *
      (genus k (IntermediateField.fixedField G) : ℤ) := by positivity
  rw [hint] at hlhs_nn
  have hfac_nn : 0 ≤ (2 ^ n : ℤ) - (2 ^ α : ℤ) * ((m : ℤ) - 1) :=
    nonneg_of_mul_nonneg_left hlhs_nn (by linarith)
  have hcast : ((2 ^ α * (m - 1) : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by
    zify [hm_pos]
    linarith
  exact Nat.cast_le.mp hcast

/-- **Cleared-denominator natural-number genus identity for $F^G$** (under standard Lean axioms):
$2^{\alpha + \beta + 1} m \, g(F^G) = (2^n - 2^\alpha (m - 1))(2^{n-1} - 2^\beta)$. -/
theorem mul_genus_fixedField_eq (G : Subgroup (F ≃ₐ[k] F)) {m α β : ℕ}
    (hα : (h.subgroupXShiftSet hk G).card = 2 ^ α)
    (hβ : (h.subgroupVerticalSet hk G).card = 2 ^ β)
    (hG : Nat.card G = m * 2 ^ (α + β)) :
    2 ^ (α + β + 1) * m * genus k (IntermediateField.fixedField G) =
      (2 ^ n - 2 ^ α * (m - 1)) * (2 ^ (n - 1) - 2 ^ β) := by
  obtain ⟨_, _, β', -, -, hβ'_le, -, hβ'_eq, -⟩ := h.exists_fixedField_card_params hk G
  have hβ_eq : β = β' := Nat.pow_right_injective le_rfl (hβ.symm.trans hβ'_eq)
  subst hβ_eq
  have hm_pos : 1 ≤ m := by
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    have hpos : 0 < Nat.card G := Nat.card_pos
    rw [hG] at hpos; exact Nat.pos_of_mul_pos_right hpos
  have hint := h.int_genus_fixedField_eq hk G hα hβ hG
  rcases lt_or_eq_of_le hβ'_le with hlt | rfl
  · have hle1 := h.two_pow_mul_sub_one_le_two_pow_of_lt hk G hα hβ hG hlt
    have hle2 : 2 ^ β ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hlt.le
    zify [hle1, hle2, hm_pos]
    simpa [mul_assoc] using hint
  · rw [Nat.sub_self, mul_zero]
    rw [sub_self, mul_zero] at hint
    have hpos : (0 : ℤ) < 2 ^ (α + (n - 1) + 1) * (m : ℤ) := by positivity
    have hg0 : (genus k (IntermediateField.fixedField G) : ℤ) = 0 :=
      (mul_eq_zero.mp hint).resolve_left hpos.ne'
    rw [Int.ofNat_eq_zero.mp hg0, mul_zero]

/-- **Genus formula for Galois subfields $F^G$** (under standard Lean axioms): for any subgroup
$G \le \mathrm{Aut}(F / k)$ with $|\mathrm{subgroupXShiftSet}(G)| = 2^\alpha$,
$|\mathrm{subgroupVerticalSet}(G)| = 2^\beta$, and $|G| = m \cdot 2^{\alpha + \beta}$,
$g(F^G) = (2^n - 2^\alpha (m - 1))(2^{n-1} - 2^\beta) / (2^{\alpha + \beta + 1} m)$. -/
theorem genus_fixedField_eq (G : Subgroup (F ≃ₐ[k] F)) {m α β : ℕ}
    (hα : (h.subgroupXShiftSet hk G).card = 2 ^ α)
    (hβ : (h.subgroupVerticalSet hk G).card = 2 ^ β)
    (hG : Nat.card G = m * 2 ^ (α + β)) :
    genus k (IntermediateField.fixedField G) =
      (2 ^ n - 2 ^ α * (m - 1)) * (2 ^ (n - 1) - 2 ^ β) / (2 ^ (α + β + 1) * m) := by
  have hm_pos : 0 < m := by
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    have hpos : 0 < Nat.card G := Nat.card_pos
    rw [hG] at hpos; exact Nat.pos_of_mul_pos_right hpos
  rw [← h.mul_genus_fixedField_eq hk G hα hβ hG,
    Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ (α + β + 1) * m)]

/-- **Rational-number genus formula for Galois subfields $F^G$** (under standard Lean axioms):
$(g(F^G) : \mathbb{Q}) = \frac{2^n - 2^\alpha (m - 1)}{2^{\alpha + \beta + 1} m}
(2^{n-1} - 2^\beta)$. -/
theorem rat_genus_fixedField_eq (G : Subgroup (F ≃ₐ[k] F)) {m α β : ℕ}
    (hα : (h.subgroupXShiftSet hk G).card = 2 ^ α)
    (hβ : (h.subgroupVerticalSet hk G).card = 2 ^ β)
    (hG : Nat.card G = m * 2 ^ (α + β)) :
    (genus k (IntermediateField.fixedField G) : ℚ) =
      ((2 ^ n : ℚ) - (2 ^ α : ℚ) * ((m : ℚ) - 1)) / (2 ^ (α + β + 1) * (m : ℚ)) *
        ((2 ^ (n - 1) : ℚ) - (2 ^ β : ℚ)) := by
  have hm_pos : 0 < m := by
    let _ : Finite (F ≃ₐ[k] F) := h.finite_aut hk
    have hpos : 0 < Nat.card G := Nat.card_pos
    rw [hG] at hpos; exact Nat.pos_of_mul_pos_right hpos
  have hden_ne : (2 ^ (α + β + 1) * (m : ℚ)) ≠ 0 := by positivity
  have hint := congrArg (Int.cast (R := ℚ)) (h.int_genus_fixedField_eq hk G hα hβ hG)
  push_cast at hint
  rw [div_mul_eq_mul_div, eq_div_iff hden_ne, mul_comm _ (2 ^ (α + β + 1) * (m : ℚ))]
  exact hint

end FiniteFieldRamification

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
