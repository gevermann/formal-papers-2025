module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajlaxmi Mukherjee, Tuhin Manna, Kamalika
   Chakraborty, Sujit Kumar Sardar, "On Union of Regular Near-rings", arXiv:2507.06572,
   https://arxiv.org/abs/2507.06572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06572.Basic

/-!
# Characterizations of Seminearrings as Unions of Regular Near-rings

This module formalizes all main structure theorems of Rajlaxmi Mukherjee, Tuhin Manna,
Kamalika Chakraborty, and Sujit Kumar Sardar, *On Union of Regular Near-rings*
(`arXiv:2507.06572`, Section 2):

## Main declarations

- `theorem_mult_reg_tfae`: Theorem 2.8, characterizing
  right-distributive seminearrings whose $\mathcal{H}^+$-classes are regular near-rings
  (equivalently, disjoint unions of regular near-rings) as GLCR seminearrings satisfying
  conditions `(A1)`–`(A3)`.
- `theorem_mult_reg_zeroSymm_tfae`: Theorem 2.9,
  the zero-symmetric counterpart for seminearrings that are both GLCR and GRCR.
- `isInverseNearRing_greensHClass_of_isGLCR_of_isMulInverse`,
  `theorem_mult_inverse_corrected_tfae`: Theorem 2.10, proving
  the forward implication and the exact corrected equivalence (with commutativity of
  multiplicative idempotents across distinct $\mathcal{H}^+$-classes) for inverse near-rings.
- `isZeroSymmetric_and_isInverseNearRing_greensHClass`,
  `theorem_mult_inverse_zeroSymm_corrected_tfae`: Theorem 2.11, the zero-symmetric inverse near-ring
  counterpart.
- `theorem_mult_completelyRegular_tfae`: Theorem 2.12, characterizing GLCR
  multiplicatively completely regular seminearrings as disjoint unions of completely regular
  near-rings.
- `theorem_mult_completelyRegular_zeroSymm_tfae`: Theorem 2.13, the
  zero-symmetric completely regular counterpart.
- `isGLCR_and_isMulClifford_iff_isGLCR_and_isGRCR_and_isMulClifford`,
  `isCliffordNearRing_greensHClass_of_isGLCR_of_isMulClifford`,
  `theorem_clifford_corrected_tfae`: Theorem 2.14, proving
  `(1) ↔ (2)`, `(1) → (3) ↔ (4)`, and the exact corrected four-way equivalence for Clifford
  near-rings.

## Source correspondence

- `Union_of_regular_near-rings_Mukherjee_Manna_Sardar.tex`
  (`arXiv:2507.06572`):
  - Theorem 2.8: `theorem_mult_reg_tfae`.
  - Theorem 2.9: `theorem_mult_reg_zeroSymm_tfae`.
  - Theorem 2.10:
    `isInverseNearRing_greensHClass_of_isGLCR_of_isMulInverse`,
    `forall_isInverseNearRing_greensHClass_iff_exists_disjoint`,
    `theorem_mult_inverse_corrected_tfae`.
  - Theorem 2.11:
    `isZeroSymmetric_and_isInverseNearRing_greensHClass`,
    `forall_isZeroSymmetric_and_isInverseNearRing_greensHClass_iff_exists_disjoint`,
    `theorem_mult_inverse_zeroSymm_corrected_tfae`.
  - Theorem 2.12: `theorem_mult_completelyRegular_tfae`.
  - Theorem 2.13: `theorem_mult_completelyRegular_zeroSymm_tfae`.
  - Theorem 2.14:
    `isGLCR_and_isMulClifford_iff_isGLCR_and_isGRCR_and_isMulClifford`,
    `isCliffordNearRing_greensHClass_of_isGLCR_of_isMulClifford`,
    `forall_isCliffordNearRing_greensHClass_iff_exists_disjoint`,
    `theorem_clifford_corrected_tfae`.

## Formalization notes

In Theorems 2.10, 2.11, and 2.14,
each $\mathcal{H}^+$-class being a regular/completely regular near-ring whose *own* multiplicative
idempotents commute does not imply that multiplicative idempotents from *distinct*
$\mathcal{H}^+$-classes commute in $S$ (see `Papers/arxiv_2507_06572/Examples.lean` and
`Papers/arxiv_2507_06572/README.md`, sections `## Formalization Notes` and
`## Refuted Key Results`). We formalize the valid implications as stated and establish the exact
corrected equivalences adjoining global commutativity of multiplicative idempotents.
-/

public section

namespace Papers.arxiv_2507_06572

section MainTheorems

variable {S : Type*} [AddSemigroup S] [Semigroup S] [RightDistribClass S]

private lemma right_mul_addIdempotent {e : S} (he : e + e = e) (z : S) :
    (e * z) + (e * z) = e * z := by
  rw [← right_distrib, he]

omit [Semigroup S] [RightDistribClass S] in
private lemma exists_pairwiseDisjoint_of_forall_greensHClass {P : Set S → Prop}
    (hall : ∀ a : S, P (greensHClass a)) :
    ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, P N) ∧ ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Set.univ := by
  refine ⟨Set.range (greensHClass (S := S)), ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hall a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    exact (greensHClass_disjoint_or_eq a b).resolve_right hne
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨x, mem_greensHClass_self x⟩

/-- **Theorem 2.8**: For a right-distributive seminearring $S$, the
following are equivalent:
1. $S$ is GLCR and for each $a \in S$ there exists $b \in S$ satisfying `(A1)` $a b a = a$,
   `(A2)` $b a b = b$, and `(A3)` $(a + a^*) b, b (a + a^*) \in \mathcal{H}^+_{b a}$;
2. Every $\mathcal{H}^+$-class of $S$ is a regular near-ring;
3. $S$ is a disjoint union of regular near-rings. -/
theorem theorem_mult_reg_tfae :
    [∃ hglcr : IsGLCR S, ∀ a : S, ∃ b : S,
       a * b * a = a ∧ b * a * b = b ∧
       (a + glcrInv hglcr a) * b ∈ greensHClass (b * a) ∧
       b * (a + glcrInv hglcr a) ∈ greensHClass (b * a),
     ∀ a : S, IsRegularNearRing (greensHClass a),
     ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsRegularNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
       ⋃₀ ℱ = Set.univ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hglcr, hA⟩ a
    have hall_nr : ∀ x : S, IsSubNearRing (greensHClass x) :=
      ((@isGLCR_tfae S _ _ _).out 1 2).mp hglcr
    refine ⟨hall_nr a, fun x hxH ↦ ?_⟩
    obtain ⟨b, hxbx, hbxb, hA3_1, hA3_2⟩ := hA x
    let e := x + glcrInv hglcr x
    have he_idem : e + e = e :=
      (add_self_inv_properties (add_glcrInv_add hglcr x) (add_glcrInv_comm hglcr x)).1
    have he_H : e ∈ greensHClass x :=
      (add_self_inv_properties (add_glcrInv_add hglcr x) (add_glcrInv_comm hglcr x)).2.1
    have h_eb_bxe : GreensAddH (e * b) (b * e) :=
      (mem_greensHClass_iff.mp hA3_1).symm.trans (mem_greensHClass_iff.mp hA3_2)
    have h_eba_be : GreensAddH (e * b * x) (b * e) := by
      have h1 := greensH_mul_right hglcr.1 h_eb_bxe x
      have h2 : b * e * x = b * e := by
        calc b * e * x = b * (e * x) := mul_assoc b e x
          _ = b * e := by rw [add_glcrInv_mul_self]
      rwa [h2] at h1
    have h_eba_eb : GreensAddH (e * b * x) (e * b) := h_eba_be.trans h_eb_bxe.symm
    have heq_eba_eb : e * b * x = e * b :=
      unique_addIdempotent_in_greensHClass (mem_greensHClass_self (e * b * x))
        (right_mul_addIdempotent (right_mul_addIdempotent he_idem b) x)
        (mem_greensHClass_iff.mpr h_eba_eb) (right_mul_addIdempotent he_idem b)
    have heb_eq_e : e * b = e := by
      calc e * b = e * b * x := heq_eba_eb.symm
        _ = (e * x) * b * x := by rw [add_glcrInv_mul_self]
        _ = e * (x * b * x) := by simp only [mul_assoc]
        _ = e * x := by rw [hxbx]
        _ = e := add_glcrInv_mul_self hglcr x
    have h_xb_eb : GreensAddH (x * b) (e * b) :=
      greensH_mul_right hglcr.1 (mem_greensHClass_iff.mp he_H) b
    have h_x_xb : GreensAddH x (x * b) :=
      (mem_greensHClass_iff.mp he_H).trans (heb_eq_e ▸ h_xb_eb.symm)
    have h_x_bx : GreensAddH x (b * x) :=
      (mem_greensHClass_iff.mp he_H).trans
        ((heb_eq_e ▸ (mem_greensHClass_iff.mp hA3_1)).symm)
    have h_xb_b : GreensAddH (x * b) b := by
      have h := greensH_mul_right hglcr.1 h_x_bx b
      rwa [hbxb] at h
    exact ⟨b, mem_greensHClass_iff.mpr ((mem_greensHClass_iff.mp hxH).trans (h_x_xb.trans h_xb_b)),
      hxbx⟩
  tfae_have 2 → 3 := exists_pairwiseDisjoint_of_forall_greensHClass
  tfae_have 3 → 1 := by
    rintro ⟨ℱ, hreg, hdisj, hcov⟩
    have hdisj_sub :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsSubNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ := ⟨ℱ, fun N hN ↦ (hreg N hN).1, hdisj, hcov⟩
    have hglcr : IsGLCR S := ((@isGLCR_tfae S _ _ _).out 3 1).mp hdisj_sub
    refine ⟨hglcr, fun a ↦ ?_⟩
    have ha : a ∈ (Set.univ : Set S) := trivial
    rw [← hcov, Set.mem_sUnion] at ha
    obtain ⟨N, hNℱ, haN⟩ := ha
    obtain ⟨_, hinv⟩ := isRegularNearRing_iff_exists_isSemigroupInverse.mp (hreg N hNℱ)
    obtain ⟨b, hbN, hbab⟩ := hinv a haN
    have hN_a : N = greensHClass a :=
      subNearRing_eq_greensHClass_of_pairwiseDisjoint
        (fun M hM ↦ (hreg M hM).1) hdisj hcov hNℱ haN
    have hbaN : b * a ∈ N := (hreg N hNℱ).1.mul_mem hbN haN
    have hN_ba : N = greensHClass (b * a) :=
      subNearRing_eq_greensHClass_of_pairwiseDisjoint
        (fun M hM ↦ (hreg M hM).1) hdisj hcov hNℱ hbaN
    have hinvN : glcrInv hglcr a ∈ N := hN_a ▸ glcrInv_mem_greensHClass hglcr a
    have heN : a + glcrInv hglcr a ∈ N := (hreg N hNℱ).1.add_mem haN hinvN
    refine ⟨b, hbab.1, hbab.2, ?_, ?_⟩
    · rw [← hN_ba]
      exact (hreg N hNℱ).1.mul_mem heN hbN
    · rw [← hN_ba]
      exact (hreg N hNℱ).1.mul_mem hbN heN
  tfae_finish

/-- **Theorem 2.9**: For a right-distributive
seminearring $S$, the following are equivalent:
1. $S$ is both GLCR and GRCR and for each $a \in S$ there exists $b \in S$ satisfying
   `(A1)` $a b a = a$, `(A2)` $b a b = b$,
   and `(A3)` $(a + a^*) b, b (a + a^*) \in \mathcal{H}^+_{b a}$;
2. Every $\mathcal{H}^+$-class of $S$ is a zero-symmetric regular near-ring;
3. $S$ is a disjoint union of zero-symmetric regular near-rings. -/
theorem theorem_mult_reg_zeroSymm_tfae :
    [∃ h : IsGLCR S ∧ IsGRCR S, ∀ a : S, ∃ b : S,
       a * b * a = a ∧ b * a * b = b ∧
       (a + glcrInv h.1 a) * b ∈ greensHClass (b * a) ∧
       b * (a + glcrInv h.1 a) ∈ greensHClass (b * a),
     ∀ a : S, IsZeroSymmetricNearRing (greensHClass a) ∧ IsRegularNearRing (greensHClass a),
     ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N ∧ IsRegularNearRing N) ∧
       ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Set.univ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨⟨hglcr, hgrcr⟩, hA⟩ a
    have hall_zs : ∀ x : S, IsZeroSymmetricNearRing (greensHClass x) :=
      ((@isGLCR_and_isGRCR_tfae S _ _ _).out 1 2).mp
        (⟨hglcr, hgrcr⟩ : IsGLCR S ∧ IsGRCR S)
    have hcond1 :
        ∃ hglcr : IsGLCR S, ∀ a : S, ∃ b : S,
          a * b * a = a ∧ b * a * b = b ∧
          (a + glcrInv hglcr a) * b ∈ greensHClass (b * a) ∧
          b * (a + glcrInv hglcr a) ∈ greensHClass (b * a) := ⟨hglcr, hA⟩
    have hall_reg : ∀ x : S, IsRegularNearRing (greensHClass x) :=
      ((@theorem_mult_reg_tfae S _ _ _).out 1 2).mp hcond1
    exact ⟨hall_zs a, hall_reg a⟩
  tfae_have 2 → 3 :=
    exists_pairwiseDisjoint_of_forall_greensHClass
      (P := fun N ↦ IsZeroSymmetricNearRing N ∧ IsRegularNearRing N)
  tfae_have 3 → 1 := by
    rintro ⟨ℱ, hall, hdisj, hcov⟩
    have hdisj_zs :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hall N hN).1, hdisj, hcov⟩
    have hdisj_reg :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsRegularNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hall N hN).2, hdisj, hcov⟩
    have hglcr_grcr : IsGLCR S ∧ IsGRCR S :=
      ((@isGLCR_and_isGRCR_tfae S _ _ _).out 3 1).mp hdisj_zs
    have hcond1 :
        ∃ hglcr : IsGLCR S, ∀ a : S, ∃ b : S,
          a * b * a = a ∧ b * a * b = b ∧
          (a + glcrInv hglcr a) * b ∈ greensHClass (b * a) ∧
          b * (a + glcrInv hglcr a) ∈ greensHClass (b * a) :=
      ((@theorem_mult_reg_tfae S _ _ _).out 3 1).mp hdisj_reg
    obtain ⟨hglcr, hA⟩ := hcond1
    refine ⟨hglcr_grcr, fun a ↦ ?_⟩
    obtain ⟨b, h1, h2, h3, h4⟩ := hA a
    have hinv_eq : glcrInv hglcr a = glcrInv hglcr_grcr.1 a := rfl
    exact ⟨b, h1, h2, hinv_eq ▸ h3, hinv_eq ▸ h4⟩
  tfae_finish

/-- **Theorem 2.10, forward direction `(1) → (2)`**: If $S$ is a
GLCR and multiplicatively inverse seminearring, then every $\mathcal{H}^+$-class of $S$ is an
inverse near-ring. -/
theorem isInverseNearRing_greensHClass_of_isGLCR_of_isMulInverse
    (hglcr : IsGLCR S) (hinv : IsMulInverse S) (a : S) :
    IsInverseNearRing (greensHClass a) := by
  have hreg : ∀ x : S, IsRegularNearRing (greensHClass x) := by
    have hcond1 :
        ∃ hglcr : IsGLCR S, ∀ x : S, ∃ b : S,
          x * b * x = x ∧ b * x * b = b ∧
          (x + glcrInv hglcr x) * b ∈ greensHClass (b * x) ∧
          b * (x + glcrInv hglcr x) ∈ greensHClass (b * x) := by
      refine ⟨hglcr, fun x ↦ ?_⟩
      obtain ⟨b, ⟨hxbx, hbxb⟩, _⟩ := hinv.existsUnique_isSemigroupInverse x
      have hall_nr : ∀ z : S, IsSubNearRing (greensHClass z) :=
        ((@isGLCR_tfae S _ _ _).out 1 2).mp hglcr
      have hnr_x : IsSubNearRing (greensHClass x) := hall_nr x
      have hnr_b : IsSubNearRing (greensHClass b) := hall_nr b
      have hx_x2 : GreensAddH x (x * x) :=
        mem_greensHClass_iff.mp (hnr_x.mul_mem (mem_greensHClass_self x) (mem_greensHClass_self x))
      have hb_b2 : GreensAddH b (b * b) :=
        mem_greensHClass_iff.mp (hnr_b.mul_mem (mem_greensHClass_self b) (mem_greensHClass_self b))
      have hxb_idem : IsIdempotentElem (x * b) := by
        change (x * b) * (x * b) = x * b
        calc (x * b) * (x * b) = (x * b * x) * b := by simp only [mul_assoc]
          _ = x * b := by rw [hxbx]
      have hbx_idem : IsIdempotentElem (b * x) := by
        change (b * x) * (b * x) = b * x
        calc (b * x) * (b * x) = (b * x * b) * x := by simp only [mul_assoc]
          _ = b * x := by rw [hbxb]
      have h_xb_bx : (x * b) * (b * x) = (b * x) * (x * b) := hinv.2 _ _ hxb_idem hbx_idem
      have hxbbx_xb : GreensAddH (x * b * b * x) (x * b) := by
        have h1 := greensH_mul_right hglcr.1 hx_x2 (b * b * x)
        have h2 : x * x * (b * b * x) = x * x * b := by
          calc x * x * (b * b * x) = x * ((x * b) * (b * x)) := by simp only [mul_assoc]
            _ = x * ((b * x) * (x * b)) := by rw [h_xb_bx]
            _ = (x * b * x) * (x * b) := by simp only [mul_assoc]
            _ = x * (x * b) := by rw [hxbx]
            _ = x * x * b := (mul_assoc x x b).symm
        have h3 := greensH_mul_right hglcr.1 hx_x2.symm b
        rw [h2] at h1
        simp only [mul_assoc] at h1 h3 ⊢
        exact h1.trans h3
      have hbaab_bx : GreensAddH (b * x * x * b) (b * x) := by
        have h1 := greensH_mul_right hglcr.1 hb_b2 (x * x * b)
        have h2 : b * b * (x * x * b) = b * b * x := by
          calc b * b * (x * x * b) = b * ((b * x) * (x * b)) := by simp only [mul_assoc]
            _ = b * ((x * b) * (b * x)) := by rw [← h_xb_bx]
            _ = (b * x * b) * (b * x) := by simp only [mul_assoc]
            _ = b * (b * x) := by rw [hbxb]
            _ = b * b * x := (mul_assoc b b x).symm
        have h3 := greensH_mul_right hglcr.1 hb_b2.symm x
        rw [h2] at h1
        simp only [mul_assoc] at h1 h3 ⊢
        exact h1.trans h3
      have h_eq_mid : x * b * b * x = b * x * x * b := by
        calc x * b * b * x = (x * b) * (b * x) := by simp only [mul_assoc]
          _ = (b * x) * (x * b) := h_xb_bx
          _ = b * x * x * b := by simp only [mul_assoc]
      have h_xb_bx_H : GreensAddH (x * b) (b * x) :=
        hxbbx_xb.symm.trans (h_eq_mid ▸ hbaab_bx)
      let e := x + glcrInv hglcr x
      let f := b + glcrInv hglcr b
      have he_idem_add : e + e = e :=
        (add_self_inv_properties (add_glcrInv_add hglcr x) (add_glcrInv_comm hglcr x)).1
      have hf_idem_add : f + f = f :=
        (add_self_inv_properties (add_glcrInv_add hglcr b) (add_glcrInv_comm hglcr b)).1
      have he_H : e ∈ greensHClass x :=
        (add_self_inv_properties (add_glcrInv_add hglcr x) (add_glcrInv_comm hglcr x)).2.1
      have hf_H : f ∈ greensHClass b :=
        (add_self_inv_properties (add_glcrInv_add hglcr b) (add_glcrInv_comm hglcr b)).2.1
      have h_xb_eb : GreensAddH (x * b) (e * b) :=
        greensH_mul_right hglcr.1 (mem_greensHClass_iff.mp he_H) b
      have h_bx_fb : GreensAddH (b * x) (f * x) :=
        greensH_mul_right hglcr.1 (mem_greensHClass_iff.mp hf_H) x
      have h_eb_fx : GreensAddH (e * b) (f * x) :=
        h_xb_eb.symm.trans (h_xb_bx_H.trans h_bx_fb)
      have heb_eq_fx : e * b = f * x :=
        unique_addIdempotent_in_greensHClass (mem_greensHClass_self (e * b))
          (right_mul_addIdempotent he_idem_add b)
          (mem_greensHClass_iff.mpr h_eb_fx) (right_mul_addIdempotent hf_idem_add x)
      have he_idem_mul : IsIdempotentElem e := by
        change e * e = e
        calc e * e = (e * x) * e := by rw [add_glcrInv_mul_self]
          _ = e * (x * e) := mul_assoc e x e
          _ = e := by
                obtain ⟨z, hzH, hz_id, _⟩ := hnr_x.exists_zero
                have hz_eq : z = e :=
                  unique_addIdempotent_in_greensHClass hzH (hz_id z hzH).1 he_H he_idem_add
                have hxe_H : x * e ∈ greensHClass x :=
                  hnr_x.mul_mem (mem_greensHClass_self x) he_H
                rw [← hz_eq] at hxe_H ⊢
                exact hnr_x.zero_left_mul hzH hz_id hxe_H
      have hf_idem_mul : IsIdempotentElem f := by
        change f * f = f
        calc f * f = (f * b) * f := by rw [add_glcrInv_mul_self]
          _ = f * (b * f) := mul_assoc f b f
          _ = f := by
                obtain ⟨z, hzH, hz_id, _⟩ := hnr_b.exists_zero
                have hz_eq : z = f :=
                  unique_addIdempotent_in_greensHClass hzH (hz_id z hzH).1 hf_H hf_idem_add
                have hbf_H : b * f ∈ greensHClass b :=
                  hnr_b.mul_mem (mem_greensHClass_self b) hf_H
                rw [← hz_eq] at hbf_H ⊢
                exact hnr_b.zero_left_mul hzH hz_id hbf_H
      have hef_comm : e * f = f * e := hinv.2 e f he_idem_mul hf_idem_mul
      have heb_eq_fe : e * b = f * e := by
        calc e * b = (e * e) * b := by rw [he_idem_mul.eq]
          _ = e * (e * b) := mul_assoc e e b
          _ = e * (f * x) := by rw [heb_eq_fx]
          _ = (e * f) * x := (mul_assoc e f x).symm
          _ = (f * e) * x := by rw [hef_comm]
          _ = f * (e * x) := mul_assoc f e x
          _ = f * e := by rw [add_glcrInv_mul_self]
      have h_fe_be : GreensAddH (f * e) (b * e) :=
        greensH_mul_right hglcr.1 (mem_greensHClass_iff.mp hf_H).symm e
      refine ⟨b, hxbx, hbxb, ?_, ?_⟩
      · exact mem_greensHClass_iff.mpr (h_xb_bx_H.symm.trans h_xb_eb)
      · rw [← heb_eq_fe] at h_fe_be
        exact mem_greensHClass_iff.mpr (h_xb_bx_H.symm.trans (h_xb_eb.trans h_fe_be))
    exact ((@theorem_mult_reg_tfae S _ _ _).out 1 2).mp hcond1
  exact ⟨hreg a, fun e _ f _ he hf ↦ hinv.2 e f he hf⟩

omit [RightDistribClass S] in
/-- Equivalence of conditions `(2)` and `(3)` in Theorem 2.10. -/
theorem forall_isInverseNearRing_greensHClass_iff_exists_disjoint :
    (∀ a : S, IsInverseNearRing (greensHClass a)) ↔
      ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsInverseNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
        ⋃₀ ℱ = Set.univ := by
  refine ⟨exists_pairwiseDisjoint_of_forall_greensHClass, ?_⟩
  rintro ⟨ℱ, hinv, hdisj, hcov⟩ a
  have ha : a ∈ (Set.univ : Set S) := trivial
  rw [← hcov, Set.mem_sUnion] at ha
  obtain ⟨N, hNℱ, haN⟩ := ha
  have hN_eq : N = greensHClass a :=
    subNearRing_eq_greensHClass_of_pairwiseDisjoint (fun M hM ↦ (hinv M hM).1.1) hdisj hcov hNℱ
      haN
  exact hN_eq ▸ hinv N hNℱ

/-- **Corrected Theorem 2.10**: $S$ is GLCR and multiplicatively
inverse if and only if every $\mathcal{H}^+$-class is an inverse near-ring (equivalently, $S$ is a
disjoint union of inverse near-rings) **and** multiplicative idempotents of $S$ commute globally. -/
theorem theorem_mult_inverse_corrected_tfae :
    [IsGLCR S ∧ IsMulInverse S,
     (∀ a : S, IsInverseNearRing (greensHClass a)) ∧
       ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e,
     (∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsInverseNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
       ⋃₀ ℱ = Set.univ) ∧
       ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e].TFAE := by
  tfae_have 1 → 2 := fun ⟨hglcr, hinv⟩ ↦
    ⟨isInverseNearRing_greensHClass_of_isGLCR_of_isMulInverse hglcr hinv, hinv.2⟩
  tfae_have 2 → 3 := fun ⟨hall, hcomm⟩ ↦
    ⟨forall_isInverseNearRing_greensHClass_iff_exists_disjoint.mp hall, hcomm⟩
  tfae_have 3 → 1 := by
    rintro ⟨⟨ℱ, hinv, hdisj, hcov⟩, hcomm⟩
    have hdisj_sub :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsSubNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hinv N hN).1.1, hdisj, hcov⟩
    have hglcr : IsGLCR S := ((@isGLCR_tfae S _ _ _).out 3 1).mp hdisj_sub
    refine ⟨hglcr, ⟨fun a ↦ ?_, hcomm⟩⟩
    have ha : a ∈ (Set.univ : Set S) := trivial
    rw [← hcov, Set.mem_sUnion] at ha
    obtain ⟨N, hNℱ, haN⟩ := ha
    obtain ⟨b, _, haba⟩ := (hinv N hNℱ).1.2 a haN
    exact ⟨b, haba⟩
  tfae_finish

/-- **Theorem 2.11, forward direction
`(1) → (2)`**: If $S$ is GLCR, GRCR, and multiplicatively inverse, then every
$\mathcal{H}^+$-class of $S$ is a zero-symmetric inverse near-ring. -/
theorem isZeroSymmetric_and_isInverseNearRing_greensHClass
    (hglcr : IsGLCR S) (hgrcr : IsGRCR S) (hinv : IsMulInverse S) (a : S) :
    IsZeroSymmetricNearRing (greensHClass a) ∧ IsInverseNearRing (greensHClass a) := by
  have hall_zs : ∀ x : S, IsZeroSymmetricNearRing (greensHClass x) :=
    ((@isGLCR_and_isGRCR_tfae S _ _ _).out 1 2).mp
      (⟨hglcr, hgrcr⟩ : IsGLCR S ∧ IsGRCR S)
  exact ⟨hall_zs a, isInverseNearRing_greensHClass_of_isGLCR_of_isMulInverse hglcr hinv a⟩

omit [RightDistribClass S] in
/-- Equivalence of conditions `(2)` and `(3)` in Theorem 2.11. -/
theorem forall_isZeroSymmetric_and_isInverseNearRing_greensHClass_iff_exists_disjoint :
    (∀ a : S, IsZeroSymmetricNearRing (greensHClass a) ∧ IsInverseNearRing (greensHClass a)) ↔
      ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N ∧ IsInverseNearRing N) ∧
        ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Set.univ := by
  refine ⟨exists_pairwiseDisjoint_of_forall_greensHClass
    (P := fun N ↦ IsZeroSymmetricNearRing N ∧ IsInverseNearRing N), ?_⟩
  rintro ⟨ℱ, hall, hdisj, hcov⟩ a
  have ha : a ∈ (Set.univ : Set S) := trivial
  rw [← hcov, Set.mem_sUnion] at ha
  obtain ⟨N, hNℱ, haN⟩ := ha
  have hN_eq : N = greensHClass a :=
    subNearRing_eq_greensHClass_of_pairwiseDisjoint (fun M hM ↦ (hall M hM).1.1) hdisj hcov hNℱ
      haN
  exact hN_eq ▸ hall N hNℱ

/-- **Corrected Theorem 2.11**: $S$ is GLCR,
GRCR, and multiplicatively inverse iff every $\mathcal{H}^+$-class is a zero-symmetric inverse
near-ring (equivalently, $S$ is a disjoint union of zero-symmetric inverse near-rings) **and**
multiplicative idempotents of $S$ commute globally. -/
theorem theorem_mult_inverse_zeroSymm_corrected_tfae :
    [(IsGLCR S ∧ IsGRCR S) ∧ IsMulInverse S,
     (∀ a : S, IsZeroSymmetricNearRing (greensHClass a) ∧ IsInverseNearRing (greensHClass a)) ∧
       ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e,
     (∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N ∧ IsInverseNearRing N) ∧
       ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Set.univ) ∧
       ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e].TFAE := by
  tfae_have 1 → 2 := fun ⟨⟨hglcr, hgrcr⟩, hinv⟩ ↦
    ⟨isZeroSymmetric_and_isInverseNearRing_greensHClass hglcr hgrcr hinv, hinv.2⟩
  tfae_have 2 → 3 := fun ⟨hall, hcomm⟩ ↦
    ⟨forall_isZeroSymmetric_and_isInverseNearRing_greensHClass_iff_exists_disjoint.mp hall, hcomm⟩
  tfae_have 3 → 1 := by
    rintro ⟨⟨ℱ, hall, hdisj, hcov⟩, hcomm⟩
    have hdisj_zs :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hall N hN).1, hdisj, hcov⟩
    have hglcr_grcr : IsGLCR S ∧ IsGRCR S :=
      ((@isGLCR_and_isGRCR_tfae S _ _ _).out 3 1).mp hdisj_zs
    refine ⟨hglcr_grcr, ⟨fun a ↦ ?_, hcomm⟩⟩
    have ha : a ∈ (Set.univ : Set S) := trivial
    rw [← hcov, Set.mem_sUnion] at ha
    obtain ⟨N, hNℱ, haN⟩ := ha
    obtain ⟨b, _, haba⟩ := (hall N hNℱ).2.1.2 a haN
    exact ⟨b, haba⟩
  tfae_finish

/-- **Theorem 2.12**: For a right-distributive seminearring $S$, the
following are equivalent:
1. $S$ is GLCR as well as multiplicatively completely regular;
2. Every $\mathcal{H}^+$-class of $S$ is a completely regular near-ring;
3. $S$ is a disjoint union of completely regular near-rings. -/
theorem theorem_mult_completelyRegular_tfae :
    [IsGLCR S ∧ IsMulCompletelyRegular S,
     ∀ a : S, IsCompletelyRegularNearRing (greensHClass a),
     ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsCompletelyRegularNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
       ⋃₀ ℱ = Set.univ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hglcr, hmcr⟩ a
    have hall_nr : ∀ z : S, IsSubNearRing (greensHClass z) :=
      ((@isGLCR_tfae S _ _ _).out 1 2).mp hglcr
    refine ⟨hall_nr a, fun y hyH ↦ ?_⟩
    obtain ⟨c, ⟨⟨hycy, hcyc⟩, hcomm⟩, _⟩ := hmcr.existsUnique_comm_inverse y
    let y' := glcrInv hglcr y
    have hy'_H : GreensAddH y y' := mem_greensHClass_iff.mp (glcrInv_mem_greensHClass hglcr y)
    have h_y_y'cy : GreensAddH y (y' * c * y) := by
      have h1 := greensH_mul_right hglcr.1 hy'_H (c * y)
      rw [← mul_assoc y c y, hycy, ← mul_assoc y' c y] at h1
      exact h1
    have hy'y_H : GreensAddH y (y' * y) :=
      mem_greensHClass_iff.mp
        ((hall_nr y).mul_mem (glcrInv_mem_greensHClass hglcr y) (mem_greensHClass_self y))
    have h_yc_y'cy : GreensAddH (y * c) (y' * c * y) := by
      have h1 := greensH_mul_right hglcr.1 hy'y_H c
      have h2 : y' * y * c = y' * c * y := by
        calc y' * y * c = y' * (y * c) := mul_assoc y' y c
          _ = y' * (c * y) := by rw [hcomm]
          _ = y' * c * y := (mul_assoc y' c y).symm
      rwa [h2] at h1
    have h_y_yc : GreensAddH y (y * c) := h_y_y'cy.trans h_yc_y'cy.symm
    have h_y_cy : GreensAddH y (c * y) := hcomm.eq ▸ h_y_yc
    have h_yc_c : GreensAddH (y * c) c := by
      have h1 := greensH_mul_right hglcr.1 h_y_cy c
      rwa [hcyc] at h1
    exact ⟨c, mem_greensHClass_iff.mpr ((mem_greensHClass_iff.mp hyH).trans (h_y_yc.trans h_yc_c)),
      hycy, hcomm⟩
  tfae_have 2 → 3 := exists_pairwiseDisjoint_of_forall_greensHClass
  tfae_have 3 → 1 := by
    rintro ⟨ℱ, hcr, hdisj, hcov⟩
    have hdisj_sub :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsSubNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hcr N hN).1, hdisj, hcov⟩
    refine ⟨((@isGLCR_tfae S _ _ _).out 3 1).mp hdisj_sub, fun a ↦ ?_⟩
    have ha : a ∈ (Set.univ : Set S) := trivial
    rw [← hcov, Set.mem_sUnion] at ha
    obtain ⟨N, hNℱ, haN⟩ := ha
    obtain ⟨c, _, h1, h2⟩ := (hcr N hNℱ).2 a haN
    exact ⟨c, h1, h2⟩
  tfae_finish

/-- **Theorem 2.13**: For a right-distributive seminearring $S$, the
following are equivalent:
1. $S$ is both GLCR and GRCR as well as multiplicatively completely regular;
2. Every $\mathcal{H}^+$-class of $S$ is a completely regular, zero-symmetric near-ring;
3. $S$ is a disjoint union of completely regular, zero-symmetric near-rings. -/
theorem theorem_mult_completelyRegular_zeroSymm_tfae :
    [(IsGLCR S ∧ IsGRCR S) ∧ IsMulCompletelyRegular S,
     ∀ a : S, IsZeroSymmetricNearRing (greensHClass a) ∧
       IsCompletelyRegularNearRing (greensHClass a),
     ∃ ℱ : Set (Set S),
       (∀ N ∈ ℱ, IsZeroSymmetricNearRing N ∧ IsCompletelyRegularNearRing N) ∧
       ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Set.univ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hgg, hmcr⟩ a
    have hall_zs : ∀ x : S, IsZeroSymmetricNearRing (greensHClass x) :=
      ((@isGLCR_and_isGRCR_tfae S _ _ _).out 1 2).mp hgg
    have hall_cr : ∀ x : S, IsCompletelyRegularNearRing (greensHClass x) :=
      ((@theorem_mult_completelyRegular_tfae S _ _ _).out 1 2).mp
        (⟨hgg.1, hmcr⟩ : IsGLCR S ∧ IsMulCompletelyRegular S)
    exact ⟨hall_zs a, hall_cr a⟩
  tfae_have 2 → 3 :=
    exists_pairwiseDisjoint_of_forall_greensHClass
      (P := fun N ↦ IsZeroSymmetricNearRing N ∧ IsCompletelyRegularNearRing N)
  tfae_have 3 → 1 := by
    rintro ⟨ℱ, hall, hdisj, hcov⟩
    have hdisj_zs :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hall N hN).1, hdisj, hcov⟩
    have hdisj_cr :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsCompletelyRegularNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hall N hN).2, hdisj, hcov⟩
    have hgg : IsGLCR S ∧ IsGRCR S :=
      ((@isGLCR_and_isGRCR_tfae S _ _ _).out 3 1).mp hdisj_zs
    have hcr : IsGLCR S ∧ IsMulCompletelyRegular S :=
      ((@theorem_mult_completelyRegular_tfae S _ _ _).out 3 1).mp hdisj_cr
    exact ⟨hgg, hcr.2⟩
  tfae_finish

/-- **Theorem 2.14, `(1) → (3)`**: If $S$ is GLCR and
multiplicatively Clifford, then every $\mathcal{H}^+$-class of $S$ is a Clifford near-ring. -/
theorem isCliffordNearRing_greensHClass_of_isGLCR_of_isMulClifford
    (hglcr : IsGLCR S) (hcliff : IsMulClifford S) (a : S) :
    IsCliffordNearRing (greensHClass a) := by
  have hall_cr : ∀ x : S, IsCompletelyRegularNearRing (greensHClass x) :=
    ((@theorem_mult_completelyRegular_tfae S _ _ _).out 1 2).mp
      (⟨hglcr, hcliff.1⟩ : IsGLCR S ∧ IsMulCompletelyRegular S)
  exact ⟨hall_cr a, fun e _ f _ he hf ↦ hcliff.2 e f he hf⟩

/-- **Theorem 2.14, `(1) ↔ (2)`**: A multiplicatively Clifford
seminearring is GLCR if and only if it is both GLCR and GRCR (because every Clifford near-ring is
zero-symmetric). -/
theorem isGLCR_and_isMulClifford_iff_isGLCR_and_isGRCR_and_isMulClifford :
    (IsGLCR S ∧ IsMulClifford S) ↔ ((IsGLCR S ∧ IsGRCR S) ∧ IsMulClifford S) := by
  refine ⟨fun ⟨hglcr, hcliff⟩ ↦ ⟨?_, hcliff⟩, fun ⟨hgg, hcliff⟩ ↦ ⟨hgg.1, hcliff⟩⟩
  refine ((@isGLCR_and_isGRCR_tfae S _ _ _).out 2 1).mp fun a ↦ ?_
  exact (isCliffordNearRing_greensHClass_of_isGLCR_of_isMulClifford
    hglcr hcliff a).isZeroSymmetricNearRing

omit [RightDistribClass S] in
/-- Equivalence of conditions `(3)` and `(4)` in Theorem 2.14. -/
theorem forall_isCliffordNearRing_greensHClass_iff_exists_disjoint :
    (∀ a : S, IsCliffordNearRing (greensHClass a)) ↔
      ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsCliffordNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
        ⋃₀ ℱ = Set.univ := by
  refine ⟨exists_pairwiseDisjoint_of_forall_greensHClass, ?_⟩
  rintro ⟨ℱ, hcl, hdisj, hcov⟩ a
  have ha : a ∈ (Set.univ : Set S) := trivial
  rw [← hcov, Set.mem_sUnion] at ha
  obtain ⟨N, hNℱ, haN⟩ := ha
  have hN_eq : N = greensHClass a :=
    subNearRing_eq_greensHClass_of_pairwiseDisjoint (fun M hM ↦ (hcl M hM).1.1) hdisj hcov hNℱ
      haN
  exact hN_eq ▸ hcl N hNℱ

/-- **Corrected Theorem 2.14**: For a right-distributive seminearring
$S$, the following are equivalent:
1. $S$ is GLCR and multiplicatively Clifford;
2. $S$ is both GLCR and GRCR and multiplicatively Clifford;
3. Every $\mathcal{H}^+$-class of $S$ is a Clifford near-ring **and** multiplicative idempotents of
   $S$ commute globally;
4. $S$ is a disjoint union of Clifford near-rings **and** multiplicative idempotents of $S$
   commute globally. -/
theorem theorem_clifford_corrected_tfae :
    [IsGLCR S ∧ IsMulClifford S,
     (IsGLCR S ∧ IsGRCR S) ∧ IsMulClifford S,
     (∀ a : S, IsCliffordNearRing (greensHClass a)) ∧
       ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e,
     (∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsCliffordNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
       ⋃₀ ℱ = Set.univ) ∧
       ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e].TFAE := by
  tfae_have 1 → 2 := isGLCR_and_isMulClifford_iff_isGLCR_and_isGRCR_and_isMulClifford.mp
  tfae_have 2 → 3 := fun ⟨hgg, hcliff⟩ ↦
    ⟨isCliffordNearRing_greensHClass_of_isGLCR_of_isMulClifford hgg.1 hcliff, hcliff.2⟩
  tfae_have 3 → 4 := fun ⟨hall, hcomm⟩ ↦
    ⟨forall_isCliffordNearRing_greensHClass_iff_exists_disjoint.mp hall, hcomm⟩
  tfae_have 4 → 1 := by
    rintro ⟨⟨ℱ, hcl, hdisj, hcov⟩, hcomm⟩
    have hdisj_sub :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsSubNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ :=
      ⟨ℱ, by intro N hN; exact (hcl N hN).1.1, hdisj, hcov⟩
    refine ⟨((@isGLCR_tfae S _ _ _).out 3 1).mp hdisj_sub, ⟨fun a ↦ ?_, hcomm⟩⟩
    have ha : a ∈ (Set.univ : Set S) := trivial
    rw [← hcov, Set.mem_sUnion] at ha
    obtain ⟨N, hNℱ, haN⟩ := ha
    obtain ⟨c, _, h1, h2⟩ := (hcl N hNℱ).1.2 a haN
    exact ⟨c, h1, h2⟩
  tfae_finish

end MainTheorems

end Papers.arxiv_2507_06572
