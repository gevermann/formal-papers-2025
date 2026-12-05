module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Eduard Schesler, "A branch
   group with unsolvable conjugacy problem", arXiv:2509.12161, https://arxiv.org/abs/2509.12161v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12161.TildeAut
public import PaperLib.GroupTheory.Pushout.CoprodWord
public import PaperLib.Computability.EffectiveAlgebra.Conjugacy
public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Truncated

/-!
# Preservation of Conjugacy Classes and Frattini Embedding (`arXiv:2509.12161v2`)

Formalizes Section 5 ("Preservation of the conjugacy classes") of Alex Bishop and Eduard Schesler,
*A branch group with unsolvable conjugacy problem* (`arXiv:2509.12161v2`):

1. **Free product and $H$-length complexity**: the free product `FreeProd N ℓ := H * B_ℓ`, the
   surjective canonical homomorphism `prHom N ℓ : FreeProd N ℓ →* Gamma N ℓ`, and the minimal
   $H$-length `gammaHLength N ℓ`.
2. **Fragmented subwords**: `IsFragmentedSubword` and its equivalence
   `isFragmentedSubword_iff_sublist` with `List.Sublist`.
3. **Section length contraction**: `length_contraction_base_case`, `length_contraction`,
   `gammaHLength_sectionAt_le`, and `gammaHLength_sectionAt_lt`.
4. **Non-finitarity, Frattini embedding, and unsolvable conjugacy problem**:
   `not_isFinitary_tildeAut`, `gammaEmbed`, `fratiniEmbedding_tildeAut`, and
   `not_hasSolvableConjugacyProblem_Gamma`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_12161.FreeProd`, `prHom`, `prHom_surjective`
- `gammaHLength`, `exists_prHom_eq_of_gammaHLength`, `gammaHLength_le_of_prHom`,
  `gammaHLength_eq_zero_iff`
- `IsFragmentedSubword`, `isFragmentedSubword_iff_sublist`
- `length_contraction_base_case`, `evalAltRightWords`, `length_contraction`,
  `gammaHLength_sectionAt_le`, `gammaHLength_sectionAt_lt`
- `not_isFinitary_tildeAut`, `gammaEmbed`, `fratiniEmbedding_tildeAut`,
  `not_hasSolvableConjugacyProblem_Gamma`

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), Section 5:
  `\label{def:fragmented-subword}` (`IsFragmentedSubword`),
  `\label{lem:length-contraction-base-case}` (`length_contraction_base_case`),
  `\label{lem:length-contraction}` (`length_contraction`),
  `\label{thm:fratini-embedding}` (`fratiniEmbedding_tildeAut`),
  `\label{cor:conjugate-iff}` (`not_hasSolvableConjugacyProblem_Gamma`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12161

public section

open scoped SeqTreeWord

/-! ### 1. Free Product $F_\ell = H * B_\ell$, Projection $\mathrm{pr}_\ell$, and $H$-Length -/

/-- The free product $F_\ell := H * B_\ell$. -/
abbrev FreeProd {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) : Type _ :=
  Monoid.Coprod (HGroup G) (BSubgroup N ℓ)

/-- Canonical homomorphism $\mathrm{pr}_\ell : F_\ell \to \Gamma_\ell$ sending $h \in H$ to
$\widetilde{h}^{[\ell]}$ and $b \in B_\ell$ to $b$. -/
noncomputable def prHom {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    FreeProd N ℓ →* Gamma N ℓ :=
  Monoid.Coprod.lift
    (MonoidHom.codRestrict (tildeAut N ℓ) (Gamma N ℓ) (tildeAut_mem_Gamma N ℓ))
    (Subgroup.inclusion (BSubgroup_le_Gamma N ℓ))

theorem prHom_def {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    prHom N ℓ = Monoid.Coprod.lift
      (MonoidHom.codRestrict (tildeAut N ℓ) (Gamma N ℓ) (tildeAut_mem_Gamma N ℓ))
      (Subgroup.inclusion (BSubgroup_le_Gamma N ℓ)) := by
  rfl

@[simp]
theorem prHom_inl {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G) :
    prHom N ℓ (Monoid.Coprod.inl h) = ⟨tildeAut N ℓ h, tildeAut_mem_Gamma N ℓ h⟩ :=
  Monoid.Coprod.lift_apply_inl _ _ h

@[simp]
theorem prHom_inr {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (b : BSubgroup N ℓ) :
    prHom N ℓ (Monoid.Coprod.inr b) = ⟨b.1, BSubgroup_le_Gamma N ℓ b.2⟩ :=
  Monoid.Coprod.lift_apply_inr _ _ b

theorem prHom_surjective {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Function.Surjective (prHom N ℓ) := by
  intro γ
  have hmem : γ.1 ∈ Subgroup.closure (Set.range (tildeAut N ℓ) ∪ (BSubgroup N ℓ : Set _)) := by
    rw [← Gamma_eq_closure]; exact γ.2
  have hex : ∀ x ∈ Subgroup.closure (Set.range (tildeAut N ℓ) ∪ (BSubgroup N ℓ : Set _)),
      ∃ w : FreeProd N ℓ,
        (prHom N ℓ w : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨h, rfl⟩ | hy
      · exact ⟨Monoid.Coprod.inl h, by simp⟩
      · exact ⟨Monoid.Coprod.inr ⟨y, hy⟩, by simp⟩
    | one => exact ⟨1, by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨wa, hwa⟩ := iha; obtain ⟨wb, hwb⟩ := ihb
      exact ⟨wa * wb, by simp [hwa, hwb]⟩
    | inv a _ iha =>
      obtain ⟨wa, hwa⟩ := iha
      exact ⟨wa⁻¹, by simp [hwa]⟩
  obtain ⟨w, hw⟩ := hex γ.1 hmem
  exact ⟨w, Subtype.ext hw⟩

/-- Complexity $\lVert \gamma \rVert_H$ on $\Gamma_\ell$, defined as the minimum $H$-length
`Monoid.Coprod.leftWordLength w` over all $w \in F_\ell$ with $\mathrm{pr}_\ell(w) = \gamma$. -/
noncomputable def gammaHLength {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : Gamma N ℓ) : ℕ :=
  sInf {n : ℕ | ∃ w : FreeProd N ℓ, prHom N ℓ w = γ ∧ Monoid.Coprod.leftWordLength w = n}

theorem gammaHLength_def {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (γ : Gamma N ℓ) :
    gammaHLength N ℓ γ = sInf {n : ℕ |
      ∃ w : FreeProd N ℓ, prHom N ℓ w = γ ∧ Monoid.Coprod.leftWordLength w = n} := by rfl

theorem exists_prHom_eq_of_gammaHLength {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : Gamma N ℓ) :
    ∃ w : FreeProd N ℓ, prHom N ℓ w = γ ∧
      Monoid.Coprod.leftWordLength w = gammaHLength N ℓ γ := by
  obtain ⟨w₀, hw₀⟩ := prHom_surjective N ℓ γ
  have hne : {n : ℕ | ∃ w : FreeProd N ℓ,
      prHom N ℓ w = γ ∧ Monoid.Coprod.leftWordLength w = n}.Nonempty :=
    ⟨Monoid.Coprod.leftWordLength w₀, w₀, hw₀, rfl⟩
  exact Nat.sInf_mem hne

theorem exists_evalAltRight_of_gammaHLength {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : Gamma N ℓ) :
    ∃ (bFirst : BSubgroup N ℓ) (pairs : List (HGroup G × BSubgroup N ℓ)),
      prHom N ℓ (Monoid.Coprod.evalAltRight bFirst pairs) = γ ∧
      pairs.length = gammaHLength N ℓ γ ∧
      (∀ p ∈ pairs, p.1 ≠ 1) ∧ (∀ p ∈ pairs.dropLast, p.2 ≠ 1) := by
  obtain ⟨w, hw, hlen⟩ := exists_prHom_eq_of_gammaHLength N ℓ γ
  obtain ⟨bFirst, pairs, rfl, hp, hG, hB⟩ := Monoid.Coprod.exists_evalAltRight w
  exact ⟨bFirst, pairs, hw, hp.trans hlen, hG, hB⟩

theorem gammaHLength_le_of_prHom {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {w : FreeProd N ℓ} {γ : Gamma N ℓ} (hw : prHom N ℓ w = γ) :
    gammaHLength N ℓ γ ≤ Monoid.Coprod.leftWordLength w :=
  Nat.sInf_le ⟨w, hw, rfl⟩

theorem gammaHLength_one {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    gammaHLength N ℓ 1 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (gammaHLength_le_of_prHom N ℓ (w := 1) (map_one _)).trans_eq Monoid.Coprod.leftWordLength_one

theorem gammaHLength_mul_le {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ₁ γ₂ : Gamma N ℓ) :
    gammaHLength N ℓ (γ₁ * γ₂) ≤ gammaHLength N ℓ γ₁ + gammaHLength N ℓ γ₂ := by
  obtain ⟨w₁, hw₁, hl₁⟩ := exists_prHom_eq_of_gammaHLength N ℓ γ₁
  obtain ⟨w₂, hw₂, hl₂⟩ := exists_prHom_eq_of_gammaHLength N ℓ γ₂
  have hle := gammaHLength_le_of_prHom N ℓ (show prHom N ℓ (w₁ * w₂) = γ₁ * γ₂ by
    rw [map_mul, hw₁, hw₂])
  exact hle.trans ((Monoid.Coprod.leftWordLength_mul_le w₁ w₂).trans_eq (by rw [hl₁, hl₂]))

theorem gammaHLength_eq_zero_iff {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : Gamma N ℓ) : gammaHLength N ℓ γ = 0 ↔ γ.1 ∈ BSubgroup N ℓ := by
  constructor
  · intro h0
    obtain ⟨w, hw, hl⟩ := exists_prHom_eq_of_gammaHLength N ℓ γ
    obtain ⟨b, rfl⟩ := Monoid.Coprod.leftWordLength_eq_zero_iff.mp (hl.trans h0)
    rw [← hw]; simp [b.2]
  · intro hb
    refine Nat.eq_zero_of_le_zero ?_
    exact (gammaHLength_le_of_prHom N ℓ (Subtype.ext (by simp) :
      prHom N ℓ (Monoid.Coprod.inr ⟨γ.1, hb⟩) = γ)).trans_eq (Monoid.Coprod.leftWordLength_inr _)

theorem gammaHLength_mul_right_of_mem_BSubgroup {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) (γ β : Gamma N ℓ) (hβ : β.1 ∈ BSubgroup N ℓ) :
    gammaHLength N ℓ (γ * β) = gammaHLength N ℓ γ := by
  have hβ0 : gammaHLength N ℓ β = 0 := (gammaHLength_eq_zero_iff N ℓ β).mpr hβ
  have hβinv0 : gammaHLength N ℓ β⁻¹ = 0 :=
    (gammaHLength_eq_zero_iff N ℓ β⁻¹).mpr ((BSubgroup N ℓ).inv_mem hβ)
  refine le_antisymm ((gammaHLength_mul_le N ℓ γ β).trans_eq (by rw [hβ0, add_zero])) ?_
  have hγ : γ = (γ * β) * β⁻¹ := by simp
  conv_lhs => rw [hγ]
  exact (gammaHLength_mul_le N ℓ (γ * β) β⁻¹).trans_eq (by rw [hβinv0, add_zero])

/-! ### 2. Fragmented Subwords -/

/-- A word `v` is a *fragmented subword* of `w` if $w = u_1 v_1 u_2 v_2 \cdots u_k v_k u_{k+1}$
and $v = v_1 v_2 \cdots v_k$ for words $u_i, v_i \in A^*$
(Definition `\label{def:fragmented-subword}`). -/
def IsFragmentedSubword {α : Type*} (v w : List α) : Prop :=
  ∃ (pieces : List (List α × List α)) (uLast : List α),
    v = (pieces.map Prod.snd).flatten ∧
    w = (pieces.flatMap fun p ↦ p.1 ++ p.2) ++ uLast

theorem isFragmentedSubword_def {α : Type*} (v w : List α) :
    IsFragmentedSubword v w =
      ∃ (pieces : List (List α × List α)) (uLast : List α),
        v = (pieces.map Prod.snd).flatten ∧
        w = (pieces.flatMap fun p ↦ p.1 ++ p.2) ++ uLast := by rfl

private lemma sublist_append_of_sublist {α : Type*} {a₁ a₂ b₁ b₂ : List α}
    (ha : List.Sublist a₁ a₂) (hb : List.Sublist b₁ b₂) :
    List.Sublist (a₁ ++ b₁) (a₂ ++ b₂) := by
  induction ha with
  | slnil => simpa using hb
  | cons x _ ih => exact List.Sublist.cons x ih
  | cons_cons x _ ih => exact List.Sublist.cons_cons x ih

theorem isFragmentedSubword_iff_sublist {α : Type*} (v w : List α) :
    IsFragmentedSubword v w ↔ List.Sublist v w := by
  constructor
  · rintro ⟨pieces, uLast, rfl, rfl⟩
    induction pieces with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.append_assoc]
      simpa [List.append_assoc] using sublist_append_of_sublist (List.nil_sublist p.1)
        (sublist_append_of_sublist (List.Sublist.refl p.2) ih)
  · intro h
    induction h with
    | slnil => exact ⟨[], [], rfl, rfl⟩
    | cons a _ ih =>
      rcases ih with ⟨ps, u, hv, hw⟩
      exact ⟨([a], []) :: ps, u, by simpa using hv, by simpa using hw⟩
    | cons_cons a _ ih =>
      rcases ih with ⟨ps, u, hv, hw⟩
      exact ⟨([], [a]) :: ps, u, by simpa using hv, by simpa using hw⟩

/-! ### 3. Section Length Contraction -/

private lemma bAut_eq_rootedAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (σ : alternatingGroup (Alphabet N ℓ)) :
    bAut N ℓ σ = SeqTreeAut.rootedAut (σ : Equiv.Perm (Alphabet N ℓ)) :=
  eq_of_firstLevelPerm_eq_of_sectionAt_eq N ℓ
    (by simp [SeqTreeAut.firstLevelPerm_rootedAut]) fun _ ↦ by simp

private lemma sectionAt_tildeAut_eq_tildeAut_or_mem_BSubgroup {G : Type*} [Group G]
    (N : ResidualChain G) (ℓ : ℕ) (h : HGroup G) (d : Alphabet N ℓ) :
    (d = Sum.inr .x ∧ sectionAt N ℓ (tildeAut N ℓ h) d = tildeAut N (ℓ + 1) h) ∨
      ∃ β : BSubgroup N (ℓ + 1), sectionAt N ℓ (tildeAut N ℓ h) d = β.1 := by
  by_cases hdx : d = Sum.inr .x
  · subst hdx; exact Or.inl ⟨rfl, sectionAt_tildeAut_x N ℓ h⟩
  · right
    by_cases hdy : d = Sum.inr .y
    · subst hdy
      exact ⟨⟨bAut N (ℓ + 1) (phiAction N (ℓ + 1) h.1), bAut_mem_BSubgroup _ _ _⟩,
        by rw [sectionAt_tildeAut_y, ← bAut_eq_rootedAut]⟩
    · by_cases hdz : d = Sum.inr .z
      · subst hdz
        exact ⟨⟨bAut N (ℓ + 1) (psiAction N (ℓ + 1) h.2), bAut_mem_BSubgroup _ _ _⟩,
          by rw [sectionAt_tildeAut_z, ← bAut_eq_rootedAut]⟩
      · exact ⟨1, by rw [sectionAt_tildeAut_other N ℓ h hdx hdy hdz]; rfl⟩

private lemma sectionAt_prHom_single {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ : BSubgroup N ℓ) (h₁ : HGroup G) (d : Alphabet N ℓ) :
    sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂)])).1 d =
      sectionAt N ℓ (tildeAut N ℓ h₁) (b₂.1.firstLevelPerm d) := by
  rw [Monoid.Coprod.evalAltRight_cons, Monoid.Coprod.evalAltRight_nil]
  simp only [map_mul, prHom_inr, prHom_inl, Subgroup.coe_mul]
  rw [sectionAt_mul, sectionAt_eq_one_of_mem_BSubgroup N ℓ b₂.2 d, mul_one,
    sectionAt_mul, sectionAt_eq_one_of_mem_BSubgroup N ℓ b₁.2, one_mul]

private lemma sectionAt_prHom_double {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ b₃ : BSubgroup N ℓ) (h₁ h₂ : HGroup G) (d : Alphabet N ℓ) :
    sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂), (h₂, b₃)])).1 d =
      sectionAt N ℓ (tildeAut N ℓ h₁) (b₂.1.firstLevelPerm (b₃.1.firstLevelPerm d)) *
        sectionAt N ℓ (tildeAut N ℓ h₂) (b₃.1.firstLevelPerm d) := by
  have hev : Monoid.Coprod.evalAltRight b₁ [(h₁, b₂), (h₂, b₃)] =
      Monoid.Coprod.evalAltRight b₁ [(h₁, b₂)] *
        (Monoid.Coprod.inl h₂ * Monoid.Coprod.inr b₃) := by
    rw [Monoid.Coprod.evalAltRight_cons, Monoid.Coprod.evalAltRight_cons,
      Monoid.Coprod.evalAltRight_nil, Monoid.Coprod.evalAltRight_cons,
      Monoid.Coprod.evalAltRight_nil]
    group
  rw [hev, map_mul, Subgroup.coe_mul, sectionAt_mul]
  congr 1
  · simp only [map_mul, prHom_inl, prHom_inr, Subgroup.coe_mul, SeqTreeAut.firstLevelPerm_mul,
      firstLevelPerm_tildeAut, one_mul]
    exact sectionAt_prHom_single N ℓ b₁ b₂ h₁ (b₃.1.firstLevelPerm d)
  · simp only [map_mul, prHom_inl, prHom_inr, Subgroup.coe_mul]
    rw [sectionAt_mul, sectionAt_eq_one_of_mem_BSubgroup N ℓ b₃.2 d, mul_one]

private lemma length_contraction_base_one {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ : BSubgroup N ℓ) (h₁ : HGroup G) (d : Alphabet N ℓ) :
    ∃ w_d : FreeProd N (ℓ + 1),
      prHom N (ℓ + 1) w_d =
        ⟨sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂)])).1 d,
          sectionAt_mem_Gamma N ℓ
            (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂)])).2 d⟩ ∧
      ((∃ β : BSubgroup N (ℓ + 1), w_d = Monoid.Coprod.inr β) ∨
        w_d = Monoid.Coprod.inl h₁) := by
  have hsec := sectionAt_prHom_single N ℓ b₁ b₂ h₁ d
  rcases sectionAt_tildeAut_eq_tildeAut_or_mem_BSubgroup N ℓ h₁ (b₂.1.firstLevelPerm d) with
    ⟨_, hEq⟩ | ⟨β, hβ⟩
  · exact ⟨Monoid.Coprod.inl h₁, Subtype.ext (by simp [hsec, hEq]), Or.inr rfl⟩
  · exact ⟨Monoid.Coprod.inr β, Subtype.ext (by simp [hsec, hβ]), Or.inl ⟨β, rfl⟩⟩

private lemma length_contraction_base_two {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ b₃ : BSubgroup N ℓ) (h₁ h₂ : HGroup G) (d : Alphabet N ℓ) :
    ∃ w'_d : FreeProd N (ℓ + 1),
      prHom N (ℓ + 1) w'_d =
        ⟨sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂), (h₂, b₃)])).1 d,
          sectionAt_mem_Gamma N ℓ
            (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂), (h₂, b₃)])).2 d⟩ ∧
      ((∃ β : BSubgroup N (ℓ + 1), w'_d = Monoid.Coprod.inr β) ∨
        w'_d = Monoid.Coprod.inl (h₁ * h₂) ∨
        (∃ β : BSubgroup N (ℓ + 1), w'_d = Monoid.Coprod.inl h₁ * Monoid.Coprod.inr β) ∨
        (∃ β : BSubgroup N (ℓ + 1), w'_d = Monoid.Coprod.inr β * Monoid.Coprod.inl h₂)) := by
  have hsec := sectionAt_prHom_double N ℓ b₁ b₂ b₃ h₁ h₂ d
  rcases sectionAt_tildeAut_eq_tildeAut_or_mem_BSubgroup N ℓ h₁
      (b₂.1.firstLevelPerm (b₃.1.firstLevelPerm d)) with ⟨_, hEq₁⟩ | ⟨β₁, hβ₁⟩ <;>
    rcases sectionAt_tildeAut_eq_tildeAut_or_mem_BSubgroup N ℓ h₂
        (b₃.1.firstLevelPerm d) with ⟨_, hEq₂⟩ | ⟨β₂, hβ₂⟩
  · exact ⟨Monoid.Coprod.inl (h₁ * h₂),
      Subtype.ext (by simp [hsec, hEq₁, hEq₂, map_mul]), Or.inr (Or.inl rfl)⟩
  · exact ⟨Monoid.Coprod.inl h₁ * Monoid.Coprod.inr β₂,
      Subtype.ext (by simp [hsec, hEq₁, hβ₂]), Or.inr (Or.inr (Or.inl ⟨β₂, rfl⟩))⟩
  · exact ⟨Monoid.Coprod.inr β₁ * Monoid.Coprod.inl h₂,
      Subtype.ext (by simp [hsec, hβ₁, hEq₂]), Or.inr (Or.inr (Or.inr ⟨β₁, rfl⟩))⟩
  · exact ⟨Monoid.Coprod.inr (β₁ * β₂),
      Subtype.ext (by simp [hsec, hβ₁, hβ₂]), Or.inl ⟨β₁ * β₂, rfl⟩⟩

/-- Section contraction base cases for length-1 and length-2 alternating words
(Lemma `\label{lem:length-contraction-base-case}`). -/
theorem length_contraction_base_case {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ b₃ : BSubgroup N ℓ) (h₁ h₂ : HGroup G) (d : Alphabet N ℓ) :
    ∃ (w_d w'_d : FreeProd N (ℓ + 1)),
      prHom N (ℓ + 1) w_d =
        ⟨sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂)])).1 d,
          sectionAt_mem_Gamma N ℓ
            (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂)])).2 d⟩ ∧
      prHom N (ℓ + 1) w'_d =
        ⟨sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂), (h₂, b₃)])).1 d,
          sectionAt_mem_Gamma N ℓ
            (prHom N ℓ (Monoid.Coprod.evalAltRight b₁ [(h₁, b₂), (h₂, b₃)])).2 d⟩ ∧
      ((∃ β : BSubgroup N (ℓ + 1), w_d = Monoid.Coprod.inr β) ∨
        w_d = Monoid.Coprod.inl h₁) ∧
      ((∃ β : BSubgroup N (ℓ + 1), w'_d = Monoid.Coprod.inr β) ∨
        w'_d = Monoid.Coprod.inl (h₁ * h₂) ∨
        (∃ β : BSubgroup N (ℓ + 1), w'_d = Monoid.Coprod.inl h₁ * Monoid.Coprod.inr β) ∨
        (∃ β : BSubgroup N (ℓ + 1), w'_d = Monoid.Coprod.inr β * Monoid.Coprod.inl h₂)) := by
  obtain ⟨w_d, hw1, hw2⟩ := length_contraction_base_one N ℓ b₁ b₂ h₁ d
  obtain ⟨w'_d, hw'1, hw'2⟩ := length_contraction_base_two N ℓ b₁ b₂ b₃ h₁ h₂ d
  exact ⟨w_d, w'_d, hw1, hw'1, hw2, hw'2⟩

/-- Word in $F_\ell$ built from an initial element `bFirst : BSubgroup N ℓ` followed by pairs of
$H^*$-blocks (`List (HGroup G)`) and elements of `BSubgroup N ℓ`. -/
noncomputable def evalAltRightWords {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (bFirst : BSubgroup N ℓ) (blocks : List (List (HGroup G) × BSubgroup N ℓ)) :
    FreeProd N ℓ :=
  Monoid.Coprod.evalAltRight bFirst (blocks.map fun p ↦ (p.1.prod, p.2))

theorem evalAltRightWords_def {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (bFirst : BSubgroup N ℓ) (blocks : List (List (HGroup G) × BSubgroup N ℓ)) :
    evalAltRightWords N ℓ bFirst blocks =
      Monoid.Coprod.evalAltRight bFirst (blocks.map fun p ↦ (p.1.prod, p.2)) := by
  rfl

@[simp]
theorem evalAltRightWords_nil {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (bFirst : BSubgroup N ℓ) :
    evalAltRightWords N ℓ bFirst [] = Monoid.Coprod.inr bFirst := by
  simp [evalAltRightWords, Monoid.Coprod.evalAltRight_nil]

@[simp]
theorem evalAltRightWords_cons {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ : BSubgroup N ℓ) (ws : List (HGroup G))
    (blocks : List (List (HGroup G) × BSubgroup N ℓ)) :
    evalAltRightWords N ℓ b₁ ((ws, b₂) :: blocks) =
      Monoid.Coprod.inr b₁ * Monoid.Coprod.inl ws.prod * evalAltRightWords N ℓ b₂ blocks := by
  simp [evalAltRightWords, Monoid.Coprod.evalAltRight_cons]

theorem leftWordLength_evalAltRightWords_le {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (bFirst : BSubgroup N ℓ) (blocks : List (List (HGroup G) × BSubgroup N ℓ)) :
    Monoid.Coprod.leftWordLength (evalAltRightWords N ℓ bFirst blocks) ≤ blocks.length := by
  simpa [evalAltRightWords] using
    Monoid.Coprod.leftWordLength_evalAltRight_le bFirst (blocks.map fun p ↦ (p.1.prod, p.2))

private lemma evalAltRightWords_append_first {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ : BSubgroup N ℓ) (blocks : List (List (HGroup G) × BSubgroup N ℓ)) :
    evalAltRightWords N ℓ (b₁ * b₂) blocks =
      Monoid.Coprod.inr b₁ * evalAltRightWords N ℓ b₂ blocks := by
  cases blocks with
  | nil => simp [map_mul]
  | cons p bs =>
    rcases p with ⟨ws, b₃⟩
    simp only [evalAltRightWords_cons, map_mul, mul_assoc]

private lemma evalAltRightWords_cons_mul {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (b₁ b₂ b₃ : BSubgroup N ℓ) (ws : List (HGroup G))
    (blocks : List (List (HGroup G) × BSubgroup N ℓ)) :
    evalAltRightWords N ℓ b₁ ((ws, b₂ * b₃) :: blocks) =
      evalAltRightWords N ℓ b₁ [(ws, b₂)] * evalAltRightWords N ℓ b₃ blocks := by
  simp only [evalAltRightWords_cons, evalAltRightWords_nil, evalAltRightWords_append_first,
    mul_assoc]

private lemma length_contraction_aux {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    ∀ (pairs : List (HGroup G × BSubgroup N ℓ)) (bFirst : BSubgroup N ℓ) (d : Alphabet N ℓ),
      ∃ (bFirst' : BSubgroup N (ℓ + 1))
        (blocks : List (List (HGroup G) × BSubgroup N (ℓ + 1))),
        prHom N (ℓ + 1) (evalAltRightWords N (ℓ + 1) bFirst' blocks) =
          ⟨sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight bFirst pairs)).1 d,
            sectionAt_mem_Gamma N ℓ
              (prHom N ℓ (Monoid.Coprod.evalAltRight bFirst pairs)).2 d⟩ ∧
        blocks.length ≤ (pairs.length + 1) / 2 ∧
        List.Sublist (blocks.flatMap Prod.fst) (pairs.map Prod.fst)
  | [], bFirst, d => by
    refine ⟨1, [], Subtype.ext ?_, by simp, by simp⟩
    simp [Monoid.Coprod.evalAltRight_nil, sectionAt_eq_one_of_mem_BSubgroup N ℓ bFirst.2 d]
  | [(h₁, b₂)], bFirst, d => by
    obtain ⟨w_d, hw, hform⟩ := length_contraction_base_one N ℓ bFirst b₂ h₁ d
    rcases hform with ⟨β, rfl⟩ | rfl
    · exact ⟨β, [], by simpa using hw, by simp, by simp⟩
    · have heq : evalAltRightWords N (ℓ + 1) 1 [([h₁], 1)] = Monoid.Coprod.inl h₁ := by simp
      exact ⟨1, [([h₁], 1)], by rwa [heq], by simp, by simp⟩
  | (h₁, b₂) :: (h₂, b₃) :: rest, bFirst, d => by
    let u₁ := Monoid.Coprod.evalAltRight bFirst [(h₁, b₂), (h₂, b₃)]
    let u₂ := Monoid.Coprod.evalAltRight (1 : BSubgroup N ℓ) rest
    have hu : Monoid.Coprod.evalAltRight bFirst ((h₁, b₂) :: (h₂, b₃) :: rest) = u₁ * u₂ := by
      simpa [u₁, u₂] using Monoid.Coprod.evalAltRight_append bFirst [(h₁, b₂), (h₂, b₃)] rest
    obtain ⟨bFirst₂, blocks₂, hpr₂, hlen₂, hsub₂⟩ := length_contraction_aux N ℓ rest 1 d
    let d' : Alphabet N ℓ := (prHom N ℓ u₂).1.firstLevelPerm d
    obtain ⟨w₁, hw₁, hform₁⟩ := length_contraction_base_two N ℓ bFirst b₂ b₃ h₁ h₂ d'
    have hsec_mul : sectionAt N ℓ (prHom N ℓ (u₁ * u₂)).1 d =
        sectionAt N ℓ (prHom N ℓ u₁).1 d' * sectionAt N ℓ (prHom N ℓ u₂).1 d := by
      rw [map_mul, Subgroup.coe_mul, sectionAt_mul]
    have hpr_prod : ∀ (b₁' : BSubgroup N (ℓ + 1))
          (blocks₁ : List (List (HGroup G) × BSubgroup N (ℓ + 1))),
        prHom N (ℓ + 1) (evalAltRightWords N (ℓ + 1) b₁' blocks₁) =
          ⟨sectionAt N ℓ (prHom N ℓ u₁).1 d',
            sectionAt_mem_Gamma N ℓ (prHom N ℓ u₁).2 d'⟩ →
        prHom N (ℓ + 1) (evalAltRightWords N (ℓ + 1) b₁' blocks₁ *
            evalAltRightWords N (ℓ + 1) bFirst₂ blocks₂) =
          ⟨sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight bFirst
              ((h₁, b₂) :: (h₂, b₃) :: rest))).1 d,
            sectionAt_mem_Gamma N ℓ (prHom N ℓ _).2 d⟩ := by
      intro b₁' blocks₁ hpr₁
      rw [map_mul, hpr₁, hpr₂]
      exact Subtype.ext (by simp only [Subgroup.coe_mul]; rw [← hsec_mul, ← hu])
    rcases hform₁ with ⟨β, rfl⟩ | rfl | ⟨β, rfl⟩ | ⟨β, rfl⟩
    · refine ⟨β * bFirst₂, blocks₂, ?_, by simp only [List.length_cons] at hlen₂ ⊢; omega,
        by simpa using List.Sublist.trans hsub₂ (by simp)⟩
      rw [evalAltRightWords_append_first, ← evalAltRightWords_nil N (ℓ + 1) β]
      exact hpr_prod β [] (by simpa using hw₁)
    · refine ⟨1, ([h₁, h₂], bFirst₂) :: blocks₂, ?_,
        by simp only [List.length_cons] at hlen₂ ⊢; omega,
        by simpa using List.Sublist.cons_cons h₁ (List.Sublist.cons_cons h₂ hsub₂)⟩
      rw [← one_mul bFirst₂, evalAltRightWords_cons_mul]
      have heq : evalAltRightWords N (ℓ + 1) 1 [([h₁, h₂], 1)] =
          Monoid.Coprod.inl (h₁ * h₂) := by simp
      exact hpr_prod 1 [([h₁, h₂], 1)] (by rwa [heq])
    · refine ⟨1, ([h₁], β * bFirst₂) :: blocks₂, ?_,
        by simp only [List.length_cons] at hlen₂ ⊢; omega,
        by simpa using List.Sublist.cons_cons h₁ (List.Sublist.cons h₂ hsub₂)⟩
      rw [evalAltRightWords_cons_mul]
      have heq : evalAltRightWords N (ℓ + 1) 1 [([h₁], β)] =
          Monoid.Coprod.inl h₁ * Monoid.Coprod.inr β := by simp
      exact hpr_prod 1 [([h₁], β)] (by rwa [heq])
    · refine ⟨β, ([h₂], bFirst₂) :: blocks₂, ?_,
        by simp only [List.length_cons] at hlen₂ ⊢; omega,
        by simpa using List.Sublist.cons h₁ (List.Sublist.cons_cons h₂ hsub₂)⟩
      rw [← one_mul bFirst₂, evalAltRightWords_cons_mul]
      have heq : evalAltRightWords N (ℓ + 1) β [([h₂], 1)] =
          Monoid.Coprod.inr β * Monoid.Coprod.inl h₂ := by simp
      exact hpr_prod β [([h₂], 1)] (by rwa [heq])

/-- Section contraction (Lemma `\label{lem:length-contraction}`): every section of an alternating
word in $F_\ell$ of $H$-length $n$ is represented by a word in $F_{\ell+1}$ with at most
$\lceil n/2 \rceil$ blocks in $H^*$ forming a fragmented subword of $h_1 \cdots h_n$. -/
theorem length_contraction {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (bFirst : BSubgroup N ℓ) (pairs : List (HGroup G × BSubgroup N ℓ)) (d : Alphabet N ℓ) :
    ∃ (bFirst' : BSubgroup N (ℓ + 1))
      (blocks : List (List (HGroup G) × BSubgroup N (ℓ + 1))),
      prHom N (ℓ + 1) (evalAltRightWords N (ℓ + 1) bFirst' blocks) =
        ⟨sectionAt N ℓ (prHom N ℓ (Monoid.Coprod.evalAltRight bFirst pairs)).1 d,
          sectionAt_mem_Gamma N ℓ
            (prHom N ℓ (Monoid.Coprod.evalAltRight bFirst pairs)).2 d⟩ ∧
      blocks.length ≤ (pairs.length + 1) / 2 ∧
      IsFragmentedSubword (blocks.flatMap Prod.fst) (pairs.map Prod.fst) := by
  obtain ⟨bFirst', blocks, hpr, hlen, hsub⟩ := length_contraction_aux N ℓ pairs bFirst d
  exact ⟨bFirst', blocks, hpr, hlen, (isFragmentedSubword_iff_sublist _ _).mpr hsub⟩

theorem gammaHLength_sectionAt_le {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    (γ : Gamma N ℓ) (d : Alphabet N ℓ) :
    gammaHLength N (ℓ + 1) ⟨sectionAt N ℓ γ.1 d, sectionAt_mem_Gamma N ℓ γ.2 d⟩ ≤
      (gammaHLength N ℓ γ + 1) / 2 := by
  obtain ⟨bFirst, pairs, hpr, hlen, -, -⟩ := exists_evalAltRight_of_gammaHLength N ℓ γ
  obtain ⟨bFirst', blocks, hpr', hlen', -⟩ := length_contraction N ℓ bFirst pairs d
  have hpr'' : prHom N (ℓ + 1) (evalAltRightWords N (ℓ + 1) bFirst' blocks) =
      ⟨sectionAt N ℓ γ.1 d, sectionAt_mem_Gamma N ℓ γ.2 d⟩ := by simpa [hpr] using hpr'
  calc
    gammaHLength N (ℓ + 1) ⟨sectionAt N ℓ γ.1 d, sectionAt_mem_Gamma N ℓ γ.2 d⟩
      ≤ Monoid.Coprod.leftWordLength (evalAltRightWords N (ℓ + 1) bFirst' blocks) :=
        gammaHLength_le_of_prHom N (ℓ + 1) hpr''
    _ ≤ blocks.length := leftWordLength_evalAltRightWords_le N (ℓ + 1) bFirst' blocks
    _ ≤ (pairs.length + 1) / 2 := hlen'
    _ = (gammaHLength N ℓ γ + 1) / 2 := by rw [hlen]

theorem gammaHLength_sectionAt_lt {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {γ : Gamma N ℓ} (hγ : 2 ≤ gammaHLength N ℓ γ) (d : Alphabet N ℓ) :
    gammaHLength N (ℓ + 1) ⟨sectionAt N ℓ γ.1 d, sectionAt_mem_Gamma N ℓ γ.2 d⟩ <
      gammaHLength N ℓ γ := by
  have hle := gammaHLength_sectionAt_le N ℓ γ d
  omega

/-! ### 4. Non-Finitarity, Frattini Embedding, and Unsolvable Conjugacy -/

/-- For every non-trivial $g \in G$ and $\sigma \in \mathrm{Alt}(6)$,
$\widetilde{(g,\sigma)}^{[\ell]}$ is not finitary. -/
theorem not_isFinitary_tildeAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {g : G} (hg : g ≠ 1) (σ : AltLetter6) :
    ¬ (tildeAut N ℓ (g, σ)).IsFinitary := by
  intro hf
  obtain ⟨n, hn⟩ := (SeqTreeAut.isFinitary_iff).mp hf
  have hmem : ∀ m : ℕ, ℓ + n + 1 ≤ m → g ∈ N.N m := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    let k : ℕ := n + r
    have hk_idx : ℓ + n + 1 + r = ℓ + (k + 1) := by omega
    rw [hk_idx, ← phiAction_eq_one_iff N (ℓ + (k + 1)) g]
    ext a
    simp only [Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]
    let v : LevelWord (SeqTreeShift (Alphabet N) ℓ) k := fun _ ↦ Sum.inr .x
    have hv_restrict : (tildeAut N ℓ (g, σ)).restrict v = 1 := by
      have hv_eq : v = LevelWord.append (fun i : Fin n ↦ v (Fin.castAdd r i))
          (fun i : Fin r ↦ v (Fin.natAdd n i)) := (LevelWord.append_castAdd_natAdd v).symm
      rw [hv_eq, SeqTreeAut.restrict_append, hn, SeqTreeAut.one_restrict, map_one]
    let u : LevelWord (SeqTreeShift (SeqTreeShift (Alphabet N) ℓ) k) 2 := fun
      | ⟨0, _⟩ => Sum.inr .y
      | ⟨1, _⟩ => a
    let w : LevelWord (SeqTreeShift (Alphabet N) ℓ) (k + 2) := LevelWord.append v u
    have hw_smul : (tildeAut N ℓ (g, σ) • w) ⟨k + 1, by omega⟩ = a := by
      have happ := congrFun (SeqTreeAut.smul_levelWord_append (tildeAut N ℓ (g, σ)) v u)
        (Fin.natAdd k ⟨1, by omega⟩)
      rwa [hv_restrict, one_smul, LevelWord.append_natAdd] at happ
    have hw_succ := tildeAut_smul_succ N ℓ (k + 2) (g, σ) w k (by omega)
    have hallx : ∀ j : Fin (k + 2), j.1 < k → w j = Sum.inr .x := fun j hj ↦ by
      rw [show j = Fin.castAdd 2 ⟨j.1, hj⟩ from Fin.ext rfl]
      exact LevelWord.append_castAdd v u ⟨j.1, hj⟩
    have hwy : w ⟨k, by omega⟩ = Sum.inr .y := by
      change LevelWord.append v u (Fin.natAdd k ⟨0, by omega⟩) = Sum.inr .y
      rw [LevelWord.append_natAdd]
    have hwa : w ⟨k + 1, by omega⟩ = a := by
      change LevelWord.append v u (Fin.natAdd k ⟨1, by omega⟩) = a
      rw [LevelWord.append_natAdd]
    split_ifs at hw_succ
    · rw [hwa] at hw_succ; exact hw_succ.symm.trans hw_smul
  exact hg (N.eq_one_of_forall_ge (ℓ + n + 1) hmem)

/-- Canonical embedding $g \mapsto \widetilde{(g, 1)}^{[\ell]}$ from $G$ into $\Gamma_\ell$. -/
noncomputable def gammaEmbed {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    G →* Gamma N ℓ where
  toFun g := ⟨tildeAut N ℓ (g, 1), tildeAut_mem_Gamma N ℓ (g, 1)⟩
  map_one' := Subtype.ext (map_one (tildeAut N ℓ))
  map_mul' g₁ g₂ := Subtype.ext (by
    change tildeAut N ℓ (g₁ * g₂, (1 : AltLetter6)) =
      tildeAut N ℓ (g₁, 1) * tildeAut N ℓ (g₂, 1)
    rw [← map_mul]; rfl)

theorem gammaEmbed_def {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (g : G) :
    gammaEmbed N ℓ g = ⟨tildeAut N ℓ (g, 1), tildeAut_mem_Gamma N ℓ (g, 1)⟩ := by rfl

@[simp]
theorem coe_gammaEmbed {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (g : G) :
    (gammaEmbed N ℓ g : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ)) = tildeAut N ℓ (g, 1) := by rfl

theorem gammaEmbed_injective {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Function.Injective (gammaEmbed N ℓ) := fun _ _ h ↦
  congrArg Prod.fst (tildeAut_injective N ℓ (congrArg Subtype.val h))

private lemma ne_one_of_conj_gammaEmbed {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {g k : G} (hgk : ¬ IsConj g k) {γ : Gamma N ℓ}
    (hconj : γ⁻¹ * gammaEmbed N ℓ g * γ = gammaEmbed N ℓ k) : g ≠ 1 ∧ k ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_one, mul_one, inv_mul_cancel] at hconj
    have hk1 : k = 1 := gammaEmbed_injective N ℓ (by simpa using hconj.symm)
    subst hk1; exact hgk (IsConj.refl 1)
  · rintro rfl
    rw [map_one] at hconj
    have hg1' : gammaEmbed N ℓ g = 1 := by
      calc gammaEmbed N ℓ g = γ * (γ⁻¹ * gammaEmbed N ℓ g * γ) * γ⁻¹ := by group
        _ = 1 := by rw [hconj]; group
    have hg1 : g = 1 := gammaEmbed_injective N ℓ (by simpa using hg1')
    subst hg1; exact hgk (IsConj.refl 1)

private lemma sectionAt_conj_gammaEmbed {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ)
    {g k : G} {γ : Gamma N ℓ} (hconj : γ⁻¹ * gammaEmbed N ℓ g * γ = gammaEmbed N ℓ k) :
    (sectionAt N ℓ γ.1 (Sum.inr .x))⁻¹ *
        sectionAt N ℓ (tildeAut N ℓ (g, 1)) (γ.1.firstLevelPerm (Sum.inr .x)) *
        sectionAt N ℓ γ.1 (Sum.inr .x) =
      tildeAut N (ℓ + 1) (k, 1) := by
  have hsec := congrArg (fun τ ↦ sectionAt N ℓ τ (Sum.inr .x)) (congrArg Subtype.val hconj)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_gammaEmbed, sectionAt_tildeAut_x,
    sectionAt_mul, sectionAt_inv, SeqTreeAut.firstLevelPerm_inv, firstLevelPerm_tildeAut,
    Equiv.Perm.one_apply] at hsec
  simpa using hsec

private lemma not_conj_of_conj_BSubgroup_eq_tildeAut {G : Type*} [Group G] (N : ResidualChain G)
    (ℓ : ℕ) {k : G} (hk : k ≠ 1) (τ : SeqTreeAut (SeqTreeShift (Alphabet N) ℓ))
    (σ : BSubgroup N ℓ) (h : τ⁻¹ * σ.1 * τ = tildeAut N ℓ (k, 1)) : False := by
  have hfl := congrArg SeqTreeAut.firstLevelPerm h
  rw [SeqTreeAut.firstLevelPerm_mul, SeqTreeAut.firstLevelPerm_mul,
    SeqTreeAut.firstLevelPerm_inv, firstLevelPerm_tildeAut] at hfl
  have hσfl : σ.1.firstLevelPerm = 1 := by
    calc σ.1.firstLevelPerm = τ.firstLevelPerm * (τ.firstLevelPerm⁻¹ *
          σ.1.firstLevelPerm * τ.firstLevelPerm) * τ.firstLevelPerm⁻¹ := by group
      _ = 1 := by rw [hfl]; group
  obtain ⟨α, hα⟩ := (mem_BSubgroup_iff N ℓ).mp σ.2
  have hα1 : α = 1 := Subtype.ext (by rw [← firstLevelPerm_bAut N ℓ α, hα, hσfl]; rfl)
  have hσ1 : σ.1 = 1 := by rw [← hα, hα1, map_one]
  rw [hσ1, mul_one, inv_mul_cancel] at h
  have hk1 : (1, (1 : AltLetter6)) = (k, (1 : AltLetter6)) :=
    tildeAut_injective N ℓ (by change tildeAut N ℓ 1 = tildeAut N ℓ (k, 1); rwa [map_one])
  exact hk (congrArg Prod.fst hk1).symm

private lemma not_conj_tildeAut_zero {G : Type*} [Group G] (N : ResidualChain G) :
    ∀ (ℓ : ℕ) {g k : G}, ¬ IsConj g k →
      ∀ γ : Gamma N ℓ, gammaHLength N ℓ γ = 0 →
        γ⁻¹ * gammaEmbed N ℓ g * γ ≠ gammaEmbed N ℓ k := by
  intro ℓ g k hgk γ h0 hconj
  obtain ⟨-, hk⟩ := ne_one_of_conj_gammaEmbed N ℓ hgk hconj
  have hB : γ.1 ∈ BSubgroup N ℓ := (gammaHLength_eq_zero_iff N ℓ γ).mp h0
  have hsec := sectionAt_conj_gammaEmbed N ℓ hconj
  rw [sectionAt_eq_one_of_mem_BSubgroup N ℓ hB, inv_one, one_mul, mul_one] at hsec
  rcases sectionAt_tildeAut_eq_tildeAut_or_mem_BSubgroup N ℓ (g, 1)
      (γ.1.firstLevelPerm (Sum.inr .x)) with ⟨_, hEq⟩ | ⟨σ, hσ⟩
  · rw [hEq] at hsec
    have heq_gk : g = k := congrArg Prod.fst (tildeAut_injective N (ℓ + 1) hsec)
    subst heq_gk; exact hgk (IsConj.refl g)
  · rw [hσ] at hsec
    exact not_isFinitary_tildeAut N (ℓ + 1) hk 1
      (hsec ▸ isFinitary_of_mem_BSubgroup N (ℓ + 1) σ.2)

private lemma not_conj_tildeAut_one {G : Type*} [Group G] (N : ResidualChain G) :
    ∀ (ℓ : ℕ) {g k : G}, ¬ IsConj g k →
      ∀ γ : Gamma N ℓ, gammaHLength N ℓ γ = 1 →
        γ⁻¹ * gammaEmbed N ℓ g * γ ≠ gammaEmbed N ℓ k := by
  intro ℓ g k hgk γ h1 hconj
  obtain ⟨-, hk⟩ := ne_one_of_conj_gammaEmbed N ℓ hgk hconj
  obtain ⟨b₁, pairs, hpr, hlen, -, -⟩ := exists_evalAltRight_of_gammaHLength N ℓ γ
  have hlen1 : pairs.length = 1 := hlen.trans h1
  rcases pairs with _ | ⟨⟨h₁, b₂⟩, _ | _⟩
  · simp at hlen1
  · have hsec := sectionAt_conj_gammaEmbed N ℓ hconj
    obtain ⟨w_d, hw_d, hform⟩ := length_contraction_base_one N ℓ b₁ b₂ h₁ (Sum.inr .x)
    have hγsec : (prHom N (ℓ + 1) w_d).1 = sectionAt N ℓ γ.1 (Sum.inr .x) := by
      simpa [hpr] using congrArg Subtype.val hw_d
    rcases hform with ⟨τ, rfl⟩ | rfl <;>
      rcases sectionAt_tildeAut_eq_tildeAut_or_mem_BSubgroup N ℓ (g, 1)
        (γ.1.firstLevelPerm (Sum.inr .x)) with ⟨_, hEq⟩ | ⟨σ, hσ⟩
    · rw [← hγsec, hEq] at hsec; simp only [prHom_inr] at hsec
      exact not_conj_tildeAut_zero N (ℓ + 1) hgk ⟨τ.1, BSubgroup_le_Gamma N (ℓ + 1) τ.2⟩
        ((gammaHLength_eq_zero_iff N (ℓ + 1) _).mpr τ.2) (Subtype.ext hsec)
    · rw [← hγsec, hσ] at hsec; simp only [prHom_inr] at hsec
      have hmem : τ.1⁻¹ * σ.1 * τ.1 ∈ BSubgroup N (ℓ + 1) :=
        (BSubgroup N (ℓ + 1)).mul_mem ((BSubgroup N (ℓ + 1)).mul_mem
          ((BSubgroup N (ℓ + 1)).inv_mem τ.2) σ.2) τ.2
      exact not_isFinitary_tildeAut N (ℓ + 1) hk 1
        (isFinitary_of_mem_BSubgroup N (ℓ + 1) (hsec ▸ hmem))
    · rw [← hγsec, hEq] at hsec; simp only [prHom_inl] at hsec
      have hconjH : h₁⁻¹ * (g, 1) * h₁ = (k, 1) :=
        tildeAut_injective N (ℓ + 1) (by simpa [map_mul, map_inv] using hsec)
      exact hgk (isConj_iff.mpr ⟨h₁.1⁻¹, by simpa using congrArg Prod.fst hconjH⟩)
    · rw [← hγsec, hσ] at hsec; simp only [prHom_inl] at hsec
      exact not_conj_of_conj_BSubgroup_eq_tildeAut N (ℓ + 1) hk _ σ hsec
  · simp at hlen1

private lemma not_conj_tildeAut {G : Type*} [Group G] (N : ResidualChain G) :
    ∀ (n ℓ : ℕ) {g k : G}, ¬ IsConj g k →
      ∀ γ : Gamma N ℓ, gammaHLength N ℓ γ = n →
        γ⁻¹ * gammaEmbed N ℓ g * γ ≠ gammaEmbed N ℓ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact fun ℓ g k hgk γ h0 ↦ not_conj_tildeAut_zero N ℓ hgk γ h0
    · exact fun ℓ g k hgk γ h1 ↦ not_conj_tildeAut_one N ℓ hgk γ h1
    · intro ℓ g k hgk γ hm hconj
      obtain ⟨-, hk⟩ := ne_one_of_conj_gammaEmbed N ℓ hgk hconj
      let β : BSubgroup N ℓ := ⟨SeqTreeAut.rootedAut γ.1⁻¹.firstLevelPerm,
        rootedAut_firstLevelPerm_mem_BSubgroup N ℓ (γ⁻¹).2⟩
      let γ₁ : Gamma N ℓ := γ * ⟨β.1, BSubgroup_le_Gamma N ℓ β.2⟩
      let d : Alphabet N ℓ := γ.1.firstLevelPerm (Sum.inr .x)
      have hsec_eq : sectionAt N ℓ γ₁.1 d = sectionAt N ℓ γ.1 (Sum.inr .x) := by
        change sectionAt N ℓ (γ.1 * β.1) d = sectionAt N ℓ γ.1 (Sum.inr .x)
        rw [sectionAt_mul, sectionAt_eq_one_of_mem_BSubgroup N ℓ β.2 d, mul_one]
        simp [d, β, SeqTreeAut.firstLevelPerm_rootedAut, SeqTreeAut.firstLevelPerm_inv]
      have hsec := sectionAt_conj_gammaEmbed N ℓ hconj
      rw [← hsec_eq] at hsec
      rcases sectionAt_tildeAut_eq_tildeAut_or_mem_BSubgroup N ℓ (g, 1) d with
        ⟨-, hEq⟩ | ⟨σ, hσ⟩
      · rw [hEq] at hsec
        let γ' : Gamma N (ℓ + 1) := ⟨sectionAt N ℓ γ₁.1 d, sectionAt_mem_Gamma N ℓ γ₁.2 d⟩
        have hlen₁ : gammaHLength N ℓ γ₁ = m + 2 :=
          (gammaHLength_mul_right_of_mem_BSubgroup N ℓ γ _ β.2).trans hm
        have hlt : gammaHLength N (ℓ + 1) γ' < m + 2 :=
          (gammaHLength_sectionAt_lt N ℓ (by omega : 2 ≤ gammaHLength N ℓ γ₁) d).trans_eq hlen₁
        exact ih (gammaHLength N (ℓ + 1) γ') hlt (ℓ + 1) hgk γ' rfl (Subtype.ext hsec)
      · rw [hσ] at hsec
        exact not_conj_of_conj_BSubgroup_eq_tildeAut N (ℓ + 1) hk _ σ hsec

/-- For every $\ell \in \mathbb{N}_0$, the canonical homomorphism
$g \mapsto \widetilde{(g, 1)}^{[\ell]}$ is a Frattini embedding of $G$ into $\Gamma_\ell$
(Theorem `\label{thm:fratini-embedding}`). -/
theorem fratiniEmbedding_tildeAut {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) :
    Group.IsFrattiniEmbedding (gammaEmbed N ℓ) := by
  refine Group.IsFrattiniEmbedding.mk' (gammaEmbed_injective N ℓ) fun g k hconj ↦ ?_
  by_contra hgk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  exact not_conj_tildeAut N (gammaHLength N ℓ c⁻¹) ℓ hgk c⁻¹ rfl (by simpa using hc)

/-- Two elements $g, k \in G$ are conjugate in $G$ iff their images in $\Gamma_\ell$ are
conjugate in $\Gamma_\ell$ (Theorem `\label{thm:fratini-embedding}`). -/
theorem isConj_gammaEmbed_iff {G : Type*} [Group G] (N : ResidualChain G) (ℓ : ℕ) (g k : G) :
    IsConj g k ↔ IsConj (gammaEmbed N ℓ g) (gammaEmbed N ℓ k) :=
  (fratiniEmbedding_tildeAut N ℓ).isConj_iff

/-- If $G$ is finitely generated with unsolvable conjugacy problem, then $\Gamma_\ell$ has
unsolvable conjugacy problem for every $\ell \in \mathbb{N}_0$
(Corollary `\label{cor:conjugate-iff}`). -/
theorem not_hasSolvableConjugacyProblem_Gamma {G : Type*} [Group G] [Group.FG G]
    (N : ResidualChain G) (ℓ : ℕ) (hG : ¬ Group.HasSolvableConjugacyProblem G) :
    ¬ Group.HasSolvableConjugacyProblem (Gamma N ℓ) :=
  fun hΓ ↦ hG ((fratiniEmbedding_tildeAut N ℓ).hasSolvableConjugacyProblem hΓ)

end

end Papers.arxiv_2509_12161
