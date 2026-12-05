module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abuzer Gündüz, Osama A. Naji, Mehmet Özen,
   "New Results On $S-r-$ideals in Commutative Rings", arXiv:2505.19198,
   https://arxiv.org/abs/2505.19198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MultiplicativeIdeal.DedekindMertens
public import PaperLib.RingTheory.Polynomial.Ideal
public import Papers.arxiv_2505_19198.Characterizations

/-!
# $S$-$r$-Ideals in Polynomial Rings

This module formalizes Section 4 of Abuzer Gündüz, Osama A. Naji, and Mehmet Özen, *New Results On
$S$-$r$-ideals in Commutative Rings* (`arXiv:2505.19198`), characterizing when extension of ideals
along $H \hookrightarrow H[X]$ preserves and reflects the $S$-$r$-ideal property in terms of
Property A, the finite annihilator condition, and $S$-$uz$-rings. All proofs are carried out in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_19198.disjoint_map_C_iff`,
  `Papers.arxiv_2505_19198.isSRIdeal_of_map_C`: disjointness of extended ideals $A[X]$ from the
  constant submonoid $C(S)$ and unconditional descent of the $S$-$r$-ideal property from $A[X]$ to
  $A$.
- `Papers.arxiv_2505_19198.hasPropertyA_iff_forall_polynomial_contentIdeal`: characterization of
  Property A via content ideals of regular polynomials in $H[X]$ (McCoy's theorem and Proposition
  3.5 of Aliabad–Mohamadian).
- `Papers.arxiv_2505_19198.HasPropertyA.isSRIdeal_map_C`,
  `Papers.arxiv_2505_19198.HasPropertyA.isSRIdeal_iff_map_C`,
  `Papers.arxiv_2505_19198.hasPropertyA_iff_forall_isSRIdeal_iff_map_C`,
  `Papers.arxiv_2505_19198.hasPropertyA_iff_forall_isRIdeal_iff_map_C`: transfer of $S$-$r$-ideals
  to $A[X]$ via Coquand's Dedekind–Mertens theorem, equivalence of Property A with universal
  equivalence between $S$-$r$-ideals in $H$ and extended $S$-$r$-ideals in $H[X]$ when
  $S \subseteq \mathrm{reg}(H)$, and the $S = \{1\}$ specialization for $r$-ideals.
- `Papers.arxiv_2505_19198.HasFiniteAnnihilatorCondition.hasAnnihilatorCondition`,
  `Papers.arxiv_2505_19198.HasFiniteAnnihilatorCondition.hasPropertyA`,
  `Papers.arxiv_2505_19198.IsDomain.hasFiniteAnnihilatorCondition`,
  `Papers.arxiv_2505_19198.HasFiniteAnnihilatorCondition.isSRIdeal_iff_map_C`: implications from
  the finite annihilator condition to the annihilator condition and Property A, satisfaction on
  integral domains, and transfer of $S$-$r$-ideals to $A[X]$ for arbitrary submonoids $S$.
- `Papers.arxiv_2505_19198.hasPropertyA_iff_forall_ne_top_isSRIdeal_map_C`,
  `Papers.arxiv_2505_19198.not_forall_ideal_disjoint_submonoid`,
  `Papers.arxiv_2505_19198.isSUZRing_and_not_isSRIdeal_map_C_top_zmod_six`,
  `Papers.arxiv_2505_19198.hasFiniteAnnihilatorCondition_and_isSRIdeal_zmod_eight`:
  characterization of Property A on $S$-$uz$-rings via proper ideals $A \neq H$, counterexamples
  when properness is omitted, and intended-domain witnesses on $\mathbb{Z}/6\mathbb{Z}$ and
  $\mathbb{Z}/8\mathbb{Z}$.

## Source correspondence

- Section 4 (`\label{sec4}`, lines 530–580):
  - Cited characterization of Property A (`\cite[Proposition 3.5]{AM}`, line 550):
    `hasPropertyA_iff_forall_polynomial_contentIdeal`.
  - Theorem 4.1 (`\label{Poly.Ring.1}`, line 543): `disjoint_map_C_iff`, `disjoint_map_C_image_iff`,
    `isSRIdeal_of_map_C`, `HasPropertyA.isSRIdeal_map_C`, `HasPropertyA.isSRIdeal_iff_map_C`,
    `hasPropertyA_iff_forall_isSRIdeal_iff_map_C`, `hasPropertyA_iff_forall_isRIdeal_iff_map_C`.
  - Finite annihilator condition remarks and Theorem 4.2 (`\label{Poly.Ring.2}`, lines 556–569):
    `HasFiniteAnnihilatorCondition.hasAnnihilatorCondition`,
    `HasFiniteAnnihilatorCondition.hasPropertyA`, `IsDomain.hasFiniteAnnihilatorCondition`,
    `HasFiniteAnnihilatorCondition.isSRIdeal_iff_map_C`,
    `hasFiniteAnnihilatorCondition_and_isSRIdeal_zmod_eight`.
  - Corollary 4.1 (line 572): `hasPropertyA_iff_forall_ne_top_isSRIdeal_map_C`,
    `not_forall_ideal_disjoint_submonoid`, `isSUZRing_and_not_isSRIdeal_map_C_top_zmod_six`.

## Formalization Notes

- Corollary 4.1 (lines 572–576 of `arXiv:2505.19198`): The printed hypothesis requires
  $A \cap S = \varnothing$ `"for every ideal $A$ of $H$"`, and item (2) states that $A[X]$ is an
  $S$-$r$-ideal in $H[X]$ `"for every ideal $A$ of $H$"`, without restricting $A$ to proper ideals
  $A \neq H$. Because $1 \in S$, the unit ideal $A = H$ always meets $S$ at $1$
  (`not_forall_ideal_disjoint_submonoid`), making the universal hypothesis `∀ A : Ideal H,
  Disjoint (A : Set H) S` uninhabited; likewise in item (2), for $A = H$ we have $A[X] = H[X]$,
  which meets $C(S)$ at $1$ and is never an $S$-$r$-ideal. On $H = \mathbb{Z}/6\mathbb{Z}$ with
  $S = (\mathbb{Z}/6\mathbb{Z})^\times = \{1, 5\}$, all hypotheses hold for proper ideals $A \neq H$
  and $H$ satisfies Property A, while $H[X]$ is not an $S$-$r$-ideal
  (`isSUZRing_and_not_isSRIdeal_map_C_top_zmod_six`). Restricting both quantifiers over $A$ to
  proper ideals `A ≠ ⊤` restores the equivalence (via Theorem 4.1 and Proposition 2.13,
  `hasPropertyA_iff_forall_ne_top_isSRIdeal_map_C`).
-/

@[expose] public section

namespace Papers.arxiv_2505_19198

section TransferHelpers

variable {H : Type*} [CommRing H]

/-- An extended ideal $A[X]$ of $H[X]$ is disjoint from the constant submonoid $C(S)$ if and only
if $A$ is disjoint from $S$ in $H$. -/
theorem disjoint_map_C_iff {S : Submonoid H} {A : Ideal H} :
    Disjoint ((A.map Polynomial.C : Ideal (Polynomial H)) : Set (Polynomial H))
      (S.map Polynomial.C.toMonoidHom) ↔ Disjoint (A : Set H) S := by
  rw [Set.disjoint_right, Set.disjoint_right]
  refine ⟨fun h s hs hA ↦ h (Submonoid.mem_map_of_mem Polynomial.C.toMonoidHom hs)
      (Ideal.mem_map_of_mem Polynomial.C hA), fun h f hf hfA ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hf
  have hsA : s ∈ A := by
    simpa using (Ideal.mem_map_polynomial_C_iff.mp hfA) 0
  exact h hs hsA

@[simp]
theorem disjoint_map_C_image_iff {S : Submonoid H} {A : Ideal H} :
    Disjoint ((A.map Polynomial.C : Ideal (Polynomial H)) : Set (Polynomial H))
      (Polynomial.C '' (S : Set H)) ↔ Disjoint (A : Set H) S := by
  simpa using disjoint_map_C_iff (S := S) (A := A)

/-- Unconditional descent of the $S$-$r$-ideal property from the extended ideal $A[X] \subseteq
H[X]$ along $C(S)$ to $A \subseteq H$. -/
theorem isSRIdeal_of_map_C {S : Submonoid H} {A : Ideal H}
    (hA : IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C)) :
    IsSRIdeal S A := by
  have hdisj : Disjoint (A : Set H) S := disjoint_map_C_iff.mp hA.disjoint
  obtain ⟨f, hfS, hwit⟩ := hA.exists_witness
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hfS
  rw [isSRIdeal_iff_nonZeroDivisors]
  refine ⟨hdisj, s, hs, fun w z hwz hw ↦ ?_⟩
  have hCw_reg : Polynomial.C w ∈ nonZeroDivisors (Polynomial H) :=
    Polynomial.mem_nonZeroDivisors_of_coeff_mem 0 (by simpa using hw)
  have hCwCz : Polynomial.C w * Polynomial.C z ∈ A.map Polynomial.C := by
    rw [← map_mul]
    exact Ideal.mem_map_of_mem Polynomial.C hwz
  have hCsz : Polynomial.C (s * z) ∈ A.map Polynomial.C := by
    rw [map_mul]
    exact hwit (Polynomial.C w) (Polynomial.C z) hCwCz hCw_reg
  simpa using (Ideal.mem_map_polynomial_C_iff.mp hCsz) 0

end TransferHelpers

section PropertyACharacterization

variable {H : Type*} [CommRing H]

private theorem polynomial_of_finset_contentIdeal_eq_span (F : Finset H) :
    ∃ f : Polynomial H, f.contentIdeal = Ideal.span (F : Set H) := by
  classical
  induction F using Finset.induction with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨g, hg⟩ := ih
    let f : Polynomial H := Polynomial.C a + Polynomial.X * g
    refine ⟨f, le_antisymm ?_ ?_⟩
    · refine Polynomial.contentIdeal_le_iff.mpr fun n ↦ ?_
      cases n with
      | zero =>
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero]
        exact Ideal.subset_span (by simp)
      | succ n =>
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
          zero_add]
        have hgn : g.coeff n ∈ Ideal.span (s : Set H) := hg ▸ g.coeff_mem_contentIdeal n
        exact Ideal.span_mono (by simp) hgn
    · rw [Ideal.span_le]
      intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxs
      · have h0 := f.coeff_mem_contentIdeal 0
        simpa [f] using h0
      · have hmem : x ∈ g.contentIdeal := hg.symm ▸ Ideal.subset_span hxs
        have hle : g.contentIdeal ≤ f.contentIdeal := by
          refine Polynomial.contentIdeal_le_iff.mpr fun n ↦ ?_
          have hn := f.coeff_mem_contentIdeal (n + 1)
          simpa [f] using hn
        exact hle hmem

/-- A commutative ring $H$ satisfies Property A if and only if no regular polynomial $f \in H[X]$
has content ideal $c(f)$ contained in $\mathrm{zd}(H)$. -/
theorem hasPropertyA_iff_forall_polynomial_contentIdeal :
    HasPropertyA H ↔
      ∀ f : Polynomial H, (⊥ : Ideal (Polynomial H)).colon {f} = ⊥ →
        ¬ ((f.contentIdeal : Set H) ⊆ zeroDivisorSet H) := by
  rw [hasPropertyA_def]
  refine ⟨fun hA f hf hsub ↦ ?_, fun h B hFG hBzd ↦ ?_⟩
  · have hf_reg : f ∈ nonZeroDivisors (Polynomial H) :=
      colon_bot_singleton_eq_bot_iff.mp hf
    have hann : f.contentIdeal.annihilator ≠ ⊥ := hA f.contentIdeal f.contentIdeal_FG hsub
    rw [Submodule.ne_bot_iff] at hann
    obtain ⟨r, hr_mem, hr_ne⟩ := hann
    rw [Submodule.mem_annihilator] at hr_mem
    have hrf : r • f = 0 := by
      ext n
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_zero]
      exact hr_mem (f.coeff n) (f.coeff_mem_contentIdeal n)
    exact hr_ne (Polynomial.mem_nonZeroDivisors_iff.mp hf_reg r hrf)
  · obtain ⟨F, hF⟩ := hFG
    obtain ⟨f, hf_cont⟩ := polynomial_of_finset_contentIdeal_eq_span F
    have hfB : f.contentIdeal = B := hf_cont.trans hF
    have hf_sub : (f.contentIdeal : Set H) ⊆ zeroDivisorSet H := hfB ▸ hBzd
    have hf_col : (⊥ : Ideal (Polynomial H)).colon {f} ≠ ⊥ :=
      fun hcol ↦ h f hcol hf_sub
    have hf_not_reg : f ∉ nonZeroDivisors (Polynomial H) :=
      fun hreg ↦ hf_col (colon_bot_singleton_eq_bot_iff.mpr hreg)
    obtain ⟨a, ha_ne, haf⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hf_not_reg
    rw [← hfB, Submodule.ne_bot_iff]
    refine ⟨a, ?_, ha_ne⟩
    rw [Submodule.mem_annihilator]
    intro b hb
    have hle : f.contentIdeal ≤ (⊥ : Ideal H).colon {a} := by
      refine Polynomial.contentIdeal_le_iff.mpr fun n ↦ ?_
      rw [mem_colon_bot_singleton_iff, mul_comm]
      simpa [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using congrArg (fun p ↦ p.coeff n) haf
    have hba := mem_colon_bot_singleton_iff.mp (hle hb)
    rwa [smul_eq_mul, mul_comm]

end PropertyACharacterization

section PropertyAPolynomialTransfer

variable {H : Type*} [CommRing H]

/-- If $H$ satisfies Property A, then for every submonoid $S \subseteq H$ and every $S$-$r$-ideal
$A$ of $H$, the extended ideal $A[X]$ is a $C(S)$-$r$-ideal of $H[X]$. -/
theorem HasPropertyA.isSRIdeal_map_C (hprop : HasPropertyA H) {S : Submonoid H} {A : Ideal H}
    (hA : IsSRIdeal S A) :
    IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C) := by
  have hdisj : Disjoint ((A.map Polynomial.C : Ideal (Polynomial H)) : Set (Polynomial H))
      (S.map Polynomial.C.toMonoidHom) := disjoint_map_C_iff.mpr hA.disjoint
  obtain ⟨s, hs, hwit⟩ := hA.exists_witness
  rw [isSRIdeal_iff_nonZeroDivisors]
  refine ⟨hdisj, Polynomial.C s, Submonoid.mem_map_of_mem Polynomial.C.toMonoidHom hs,
    fun z w hzw hz ↦ ?_⟩
  have hz_col : (⊥ : Ideal (Polynomial H)).colon {z} = ⊥ :=
    colon_bot_singleton_eq_bot_iff.mpr hz
  have hnot_sub : ¬ ((z.contentIdeal : Set H) ⊆ zeroDivisorSet H) :=
    hasPropertyA_iff_forall_polynomial_contentIdeal.mp hprop z hz_col
  rw [Set.not_subset] at hnot_sub
  obtain ⟨r, hr_mem, hr_not_zd⟩ := hnot_sub
  have hr_reg : r ∈ nonZeroDivisors H := notMem_zeroDivisorSet_iff.mp hr_not_zd
  have hzw_le : (z * w).contentIdeal ≤ A :=
    Polynomial.contentIdeal_le_iff.mpr (Ideal.mem_map_polynomial_C_iff.mp hzw)
  have hdm : z.contentIdeal ^ (w.natDegree + 1) * w.contentIdeal ≤ A := by
    rw [Polynomial.contentIdeal_pow_succ_mul_contentIdeal_of_natDegree_le le_rfl z]
    calc
      z.contentIdeal ^ w.natDegree * (z * w).contentIdeal ≤ z.contentIdeal ^ w.natDegree * A := by
        gcongr
      _ ≤ A := Ideal.mul_le.mpr fun a _ b hb ↦ A.mul_mem_left a hb
  have hr_pow_mem : r ^ (w.natDegree + 1) ∈ z.contentIdeal ^ (w.natDegree + 1) :=
    Ideal.pow_mem_pow hr_mem (w.natDegree + 1)
  have hr_pow_reg : r ^ (w.natDegree + 1) ∈ nonZeroDivisors H :=
    Submonoid.pow_mem _ hr_reg (w.natDegree + 1)
  rw [Ideal.mem_map_polynomial_C_iff]
  intro k
  rw [Polynomial.coeff_C_mul]
  have hprod_A : r ^ (w.natDegree + 1) * w.coeff k ∈ A :=
    hdm (Submodule.mul_mem_mul hr_pow_mem (w.coeff_mem_contentIdeal k))
  exact hwit (r ^ (w.natDegree + 1)) (w.coeff k) hprod_A hr_pow_reg

/-- Over a commutative ring $H$ satisfying Property A, an ideal $A$ of $H$ is an $S$-$r$-ideal if
and only if $A[X]$ is a $C(S)$-$r$-ideal of $H[X]$. -/
theorem HasPropertyA.isSRIdeal_iff_map_C (hprop : HasPropertyA H) (S : Submonoid H) (A : Ideal H) :
    IsSRIdeal S A ↔ IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C) :=
  ⟨hprop.isSRIdeal_map_C, isSRIdeal_of_map_C⟩

/-- For any submonoid $S \subseteq \mathrm{reg}(H)$, the ring $H$ satisfies Property A if and only
if for every ideal $A$ of $H$, $A$ is an $S$-$r$-ideal in $H$ precisely when $A[X]$ is a
$C(S)$-$r$-ideal in $H[X]$. -/
theorem hasPropertyA_iff_forall_isSRIdeal_iff_map_C {S : Submonoid H}
    (hS : S ≤ nonZeroDivisors H) :
    HasPropertyA H ↔
      ∀ A : Ideal H,
        (IsSRIdeal S A ↔ IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C)) := by
  refine ⟨fun hprop A ↦ hprop.isSRIdeal_iff_map_C S A, fun hall ↦ ?_⟩
  rw [hasPropertyA_iff_forall_polynomial_contentIdeal]
  intro w hw hsub
  have hw_reg : w ∈ nonZeroDivisors (Polynomial H) := colon_bot_singleton_eq_bot_iff.mp hw
  obtain ⟨B, _, hle, hB_sr⟩ := exists_isPrime_isSRIdeal_of_subset_zeroDivisorSet hS hsub
  have hBx_sr : IsSRIdeal (S.map Polynomial.C.toMonoidHom) (B.map Polynomial.C) :=
    (hall B).mp hB_sr
  have hw_Bx : w ∈ B.map Polynomial.C :=
    Ideal.mem_map_polynomial_C_iff.mpr (Polynomial.contentIdeal_le_iff.mp hle)
  exact (mem_zeroDivisorSet_iff.mp (hBx_sr.subset_zeroDivisorSet hw_Bx)) hw_reg

/-- A commutative ring $H$ satisfies Property A if and only if for every ideal $A$ of $H$, $A$ is
an $r$-ideal in $H$ precisely when $A[X]$ is an $r$-ideal in $H[X]$. -/
theorem hasPropertyA_iff_forall_isRIdeal_iff_map_C :
    HasPropertyA H ↔
      ∀ A : Ideal H, IsRIdeal A ↔ IsRIdeal (A.map Polynomial.C) := by
  have hbot : (⊥ : Submonoid H) ≤ nonZeroDivisors H := bot_le
  rw [hasPropertyA_iff_forall_isSRIdeal_iff_map_C hbot]
  refine forall_congr' fun A ↦ ?_
  rw [Submonoid.map_bot, isSRIdeal_bot_iff, isSRIdeal_bot_iff]

end PropertyAPolynomialTransfer

section FiniteAnnihilatorCondition

variable {H : Type*} [CommRing H]

/-- Every commutative ring satisfying the finite annihilator condition also satisfies the
annihilator condition. -/
theorem HasFiniteAnnihilatorCondition.hasAnnihilatorCondition
    (hfac : HasFiniteAnnihilatorCondition H) : HasAnnihilatorCondition H := by
  rw [hasAnnihilatorCondition_def]
  intro A ⟨F, hF⟩
  by_cases hne : F.Nonempty
  · obtain ⟨w, _, hcol⟩ := (hasFiniteAnnihilatorCondition_iff_finset.mp hfac) F hne
    refine ⟨w, ?_⟩
    rw [← hcol, ← hF]
    ext x
    rw [Submodule.mem_annihilator, Submodule.mem_colon]
    simp only [Ideal.mem_bot, smul_eq_mul]
    refine ⟨fun h y hy ↦ h y (Ideal.subset_span hy), fun h y hy ↦ ?_⟩
    refine Submodule.span_induction (fun t ht ↦ h t ht) (mul_zero x)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
      (fun r u₁ _ hu₁ ↦ ?_) hy
    rw [smul_eq_mul, ← mul_assoc, mul_comm x r, mul_assoc, hu₁, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨0, ?_⟩
    simp only [Finset.coe_empty, Ideal.span_empty] at hF
    subst hF
    ext x
    rw [Submodule.mem_annihilator, mem_colon_bot_singleton_iff, mul_zero]
    simp

/-- Every commutative ring satisfying the finite annihilator condition also satisfies Property A. -/
theorem HasFiniteAnnihilatorCondition.hasPropertyA
    (hfac : HasFiniteAnnihilatorCondition H) : HasPropertyA H := by
  rw [hasPropertyA_def]
  intro B ⟨F, hF⟩ hBzd
  by_cases hne : F.Nonempty
  · obtain ⟨w, hwF, hcol⟩ := (hasFiniteAnnihilatorCondition_iff_finset.mp hfac) F hne
    have hwB : w ∈ B := hF ▸ Ideal.subset_span (Finset.mem_coe.mpr hwF)
    have hw_zd : w ∈ zeroDivisorSet H := hBzd hwB
    obtain ⟨r, hr0, hrw⟩ := mem_zeroDivisorSet_iff_exists.mp hw_zd
    have hr_col : r ∈ (⊥ : Ideal H).colon (F : Set H) := by
      rw [hcol, mem_colon_bot_singleton_iff]
      exact hrw
    rw [Submodule.ne_bot_iff]
    refine ⟨r, ?_, hr0⟩
    rw [Submodule.mem_annihilator, ← hF]
    intro y hy
    refine Submodule.span_induction
      (fun t ht ↦ by simpa [smul_eq_mul] using Submodule.mem_colon.mp hr_col t ht)
      (smul_zero r)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
      (fun c u₁ _ hu₁ ↦ ?_) hy
    simp only [smul_eq_mul] at hu₁ ⊢
    rw [← mul_assoc, mul_comm r c, mul_assoc, hu₁, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.coe_empty, Ideal.span_empty] at hF
    subst hF
    have h0_zd : (0 : H) ∈ zeroDivisorSet H := hBzd (⊥ : Ideal H).zero_mem
    obtain ⟨r, hr0, _⟩ := mem_zeroDivisorSet_iff_exists.mp h0_zd
    rw [Submodule.ne_bot_iff]
    exact ⟨r, by simp [Submodule.mem_annihilator], hr0⟩

variable (H) in
/-- Every integral domain satisfies the finite annihilator condition. -/
theorem IsDomain.hasFiniteAnnihilatorCondition [IsDomain H] :
    HasFiniteAnnihilatorCondition H := by
  rw [hasFiniteAnnihilatorCondition_def]
  intro A _ hne
  by_cases hex : ∃ w ∈ A, w ≠ 0
  · obtain ⟨w, hwA, hw0⟩ := hex
    refine ⟨w, hwA, le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)⟩
    · rw [mem_colon_bot_singleton_iff]
      exact Submodule.mem_colon.mp hr w hwA
    · rw [mem_colon_bot_singleton_iff] at hr
      have hr0 : r = 0 := (mul_eq_zero.mp hr).resolve_right hw0
      subst hr0
      exact ((⊥ : Ideal H).colon A).zero_mem
  · push Not at hex
    obtain ⟨w, hwA⟩ := hne
    refine ⟨w, hwA, ?_⟩
    ext r
    rw [Submodule.mem_colon, mem_colon_bot_singleton_iff, hex w hwA, mul_zero]
    refine ⟨fun _ ↦ rfl, fun _ a ha ↦ ?_⟩
    simp [hex a ha]

/-- Over a commutative ring $H$ satisfying the finite annihilator condition, for any submonoid
$S \subseteq H$ and any ideal $A$ of $H$, $A$ is an $S$-$r$-ideal in $H$ if and only if $A[X]$ is a
$C(S)$-$r$-ideal in $H[X]$. -/
theorem HasFiniteAnnihilatorCondition.isSRIdeal_iff_map_C
    (hfac : HasFiniteAnnihilatorCondition H) (S : Submonoid H) (A : Ideal H) :
    IsSRIdeal S A ↔ IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C) :=
  hfac.hasPropertyA.isSRIdeal_iff_map_C S A

end FiniteAnnihilatorCondition

section SUZRingCorollaryAndWitnesses

/-- If $S \subseteq \mathrm{reg}(H)$ is a finite submonoid, $H$ is an $S$-$uz$-ring, and every
proper ideal $A \neq H$ of $H$ is disjoint from $S$, then $H$ satisfies Property A if and only if
$A[X]$ is a $C(S)$-$r$-ideal of $H[X]$ for every proper ideal $A \neq H$ of $H$. -/
theorem hasPropertyA_iff_forall_ne_top_isSRIdeal_map_C {H : Type*} [CommRing H]
    {S : Submonoid H} (hS_reg : S ≤ nonZeroDivisors H) (hS_fin : (S : Set H).Finite)
    (huz : IsSUZRing S) (hdisj : ∀ A : Ideal H, A ≠ ⊤ → Disjoint (A : Set H) S) :
    HasPropertyA H ↔
      ∀ A : Ideal H, A ≠ ⊤ →
        IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C) := by
  rw [hasPropertyA_iff_forall_isSRIdeal_iff_map_C hS_reg]
  have hall_sr : ∀ A : Ideal H, Disjoint (A : Set H) S → IsSRIdeal S A :=
    (forall_isSRIdeal_iff_isSUZRing hS_fin).mpr huz
  refine ⟨fun h A hAne ↦ (h A).mp (hall_sr A (hdisj A hAne)), fun h A ↦ ?_⟩
  by_cases hAtop : A = ⊤
  · subst hAtop
    refine ⟨fun hSR ↦ (hSR.ne_top rfl).elim, fun hSR ↦ ?_⟩
    exact (hSR.ne_top (Ideal.map_top Polynomial.C)).elim
  · exact ⟨fun _ ↦ h A hAtop, fun _ ↦ hall_sr A (hdisj A hAtop)⟩

/-- No commutative ring $H$ and submonoid $S \subseteq H$ can satisfy $A \cap S = \varnothing$ for
every ideal $A$ of $H$, because $1 \in H \cap S$. -/
theorem not_forall_ideal_disjoint_submonoid {H : Type*} [CommRing H] (S : Submonoid H) :
    ¬ ∀ A : Ideal H, Disjoint (A : Set H) S := by
  intro hall
  exact Set.disjoint_left.mp (hall ⊤) Submodule.mem_top S.one_mem

private theorem hasPropertyA_zmod_six : HasPropertyA (ZMod 6) := by
  rw [hasPropertyA_def]
  intro B _ hBzd
  obtain ⟨T, hBT⟩ := forall_exists_eq_colon_bot_zmod_six B
  have hBne : B ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 6) ∈ zeroDivisorSet (ZMod 6) := hBzd (htop ▸ Submodule.mem_top)
    exact (mem_zeroDivisorSet_iff.mp h1) (Submonoid.one_mem (nonZeroDivisors (ZMod 6)))
  have hnot_all_zero : ¬ ∀ t ∈ T, t = 0 := by
    intro hall0
    apply hBne
    rw [hBT, Ideal.eq_top_iff_one, Submodule.mem_colon]
    intro t ht
    simp [hall0 t ht]
  push Not at hnot_all_zero
  obtain ⟨t, htT, ht0⟩ := hnot_all_zero
  rw [Submodule.ne_bot_iff]
  refine ⟨t, ?_, ht0⟩
  rw [Submodule.mem_annihilator, hBT]
  intro b hb
  simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon.mp hb t htT

/-- Combined intended-domain witness and properness counterexample on $H = \mathbb{Z}/6\mathbb{Z}$
and $S = (\mathbb{Z}/6\mathbb{Z})^\times$: $S \subseteq \mathrm{reg}(H)$ is finite, $H$ is an
$S$-$uz$-ring, every proper ideal $A \neq H$ is disjoint from $S$, $H$ satisfies Property A, and
$A[X]$ is a $C(S)$-$r$-ideal for every proper ideal $A \neq H$, whereas for $A = H$ the extended
ideal $H[X]$ is not a $C(S)$-$r$-ideal. -/
theorem isSUZRing_and_not_isSRIdeal_map_C_top_zmod_six :
    IsUnit.submonoid (ZMod 6) ≤ nonZeroDivisors (ZMod 6) ∧
      ((IsUnit.submonoid (ZMod 6) : Submonoid (ZMod 6)) : Set (ZMod 6)).Finite ∧
      IsSUZRing (IsUnit.submonoid (ZMod 6)) ∧
      (∀ A : Ideal (ZMod 6), A ≠ ⊤ → Disjoint (A : Set (ZMod 6)) (IsUnit.submonoid (ZMod 6))) ∧
      HasPropertyA (ZMod 6) ∧
      (∀ A : Ideal (ZMod 6), A ≠ ⊤ →
        IsSRIdeal ((IsUnit.submonoid (ZMod 6)).map Polynomial.C.toMonoidHom)
          (A.map Polynomial.C)) ∧
      ¬ IsSRIdeal ((IsUnit.submonoid (ZMod 6)).map Polynomial.C.toMonoidHom)
          ((⊤ : Ideal (ZMod 6)).map Polynomial.C) := by
  let S : Submonoid (ZMod 6) := IsUnit.submonoid (ZMod 6)
  have hS_reg : S ≤ nonZeroDivisors (ZMod 6) := fun u hu ↦ by
    change u ∈ IsUnit.submonoid (ZMod 6) at hu
    rw [IsUnit.mem_submonoid_iff] at hu
    exact hu.mem_nonZeroDivisors
  have hS_fin : (S : Set (ZMod 6)).Finite := Set.toFinite (S : Set (ZMod 6))
  have huz : IsSUZRing S := by
    rw [isSUZRing_iff_forall_mem_nonZeroDivisors]
    intro a ha
    have hua : IsUnit a :=
      (isUZRing_iff_forall_mem_nonZeroDivisors.mp (isUZRing_of_finite (H := ZMod 6))) a ha
    exact isSUnit_iff_exists.mpr ⟨1, by simpa [S, IsUnit.mem_submonoid_iff] using hua⟩
  have hdisj : ∀ A : Ideal (ZMod 6), A ≠ ⊤ → Disjoint (A : Set (ZMod 6)) S := by
    intro A hAne
    rw [Set.disjoint_left]
    intro u huA huS
    change u ∈ IsUnit.submonoid (ZMod 6) at huS
    rw [IsUnit.mem_submonoid_iff] at huS
    exact hAne (A.eq_top_of_isUnit_mem huA huS)
  have hpropA : HasPropertyA (ZMod 6) := hasPropertyA_zmod_six
  have hall_proper :
      ∀ A : Ideal (ZMod 6), A ≠ ⊤ →
        IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C) :=
    (hasPropertyA_iff_forall_ne_top_isSRIdeal_map_C hS_reg hS_fin huz hdisj).mp hpropA
  have hnot_top :
      ¬ IsSRIdeal (S.map Polynomial.C.toMonoidHom) ((⊤ : Ideal (ZMod 6)).map Polynomial.C) :=
    fun hSR ↦ hSR.ne_top (Ideal.map_top Polynomial.C)
  exact ⟨hS_reg, hS_fin, huz, hdisj, hpropA, hall_proper, hnot_top⟩

private theorem zmod_eight_annihilator_class (x : ZMod 8) :
    (⊥ : Ideal (ZMod 8)).colon {x} =
      if x = 0 then ⊤
      else if x = 4 then Ideal.span {(2 : ZMod 8)}
      else if x = 2 ∨ x = 6 then Ideal.span {(4 : ZMod 8)}
      else ⊥ := by
  have hcases : ∀ y : ZMod 8,
      y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by decide
  have hmem2 : ∀ r : ZMod 8, r ∈ Ideal.span {(2 : ZMod 8)} ↔ ∃ k : ZMod 8, r = 2 * k :=
    fun _ ↦ Ideal.mem_span_singleton.trans dvd_iff_exists_eq_mul_right
  have hmem4 : ∀ r : ZMod 8, r ∈ Ideal.span {(4 : ZMod 8)} ↔ ∃ k : ZMod 8, r = 4 * k :=
    fun _ ↦ Ideal.mem_span_singleton.trans dvd_iff_exists_eq_mul_right
  ext r
  rw [mem_colon_bot_singleton_iff]
  split_ifs with h0 h4 h26
  · subst h0
    simp
  · subst h4
    rw [hmem2]
    revert r; decide
  · rcases h26 with rfl | rfl <;> rw [hmem4] <;> (revert r; decide)
  · rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h0 rfl).elim
    · rw [Ideal.mem_bot]; revert r; decide
    · exact (h26 (Or.inl rfl)).elim
    · rw [Ideal.mem_bot]; revert r; decide
    · exact (h4 rfl).elim
    · rw [Ideal.mem_bot]; revert r; decide
    · exact (h26 (Or.inr rfl)).elim
    · rw [Ideal.mem_bot]; revert r; decide

private theorem zmod_eight_colon_chain :
    (⊥ : Ideal (ZMod 8)) ≤ Ideal.span {(4 : ZMod 8)} ∧
      Ideal.span {(4 : ZMod 8)} ≤ Ideal.span {(2 : ZMod 8)} ∧
      Ideal.span {(2 : ZMod 8)} ≤ (⊤ : Ideal (ZMod 8)) := by
  refine ⟨bot_le, Ideal.span_le.mpr ?_, le_top⟩
  rw [Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
  exact ⟨2, by decide⟩

private theorem hasFiniteAnnihilatorCondition_zmod_eight :
    HasFiniteAnnihilatorCondition (ZMod 8) := by
  rw [hasFiniteAnnihilatorCondition_iff_finset]
  intro F hne
  have hcol_inf : ∀ S : Finset (ZMod 8),
      (⊥ : Ideal (ZMod 8)).colon (S : Set (ZMod 8)) =
        S.inf fun x ↦ (⊥ : Ideal (ZMod 8)).colon {x} := by
    intro S
    ext r
    rw [Submodule.mem_colon, Submodule.mem_finsetInf]
    simp
  obtain ⟨_, h42, _⟩ := zmod_eight_colon_chain
  have htotal : ∀ a b : ZMod 8,
      (⊥ : Ideal (ZMod 8)).colon {a} ≤ (⊥ : Ideal (ZMod 8)).colon {b} ∨
        (⊥ : Ideal (ZMod 8)).colon {b} ≤ (⊥ : Ideal (ZMod 8)).colon {a} := by
    intro a b
    rw [zmod_eight_annihilator_class a, zmod_eight_annihilator_class b]
    split_ifs <;>
      first
      | exact Or.inl le_rfl
      | exact Or.inl le_top
      | exact Or.inr le_top
      | exact Or.inl bot_le
      | exact Or.inr bot_le
      | exact Or.inl h42
      | exact Or.inr h42
  suffices ∀ S : Finset (ZMod 8), S.Nonempty →
      ∃ w ∈ S, (S.inf fun x ↦ (⊥ : Ideal (ZMod 8)).colon {x}) =
        (⊥ : Ideal (ZMod 8)).colon {w} by
    obtain ⟨w, hw, heq⟩ := this F hne
    exact ⟨w, hw, (hcol_inf F).trans heq⟩
  intro S
  classical
  induction S using Finset.induction with
  | empty =>
    intro h
    exact (Finset.not_nonempty_empty h).elim
  | @insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨w, hws, hw_eq⟩ := ih hs
      rw [Finset.inf_insert, hw_eq]
      rcases htotal a w with haw | hwa
      · exact ⟨a, Finset.mem_insert_self a s, inf_eq_left.mpr haw⟩
      · exact ⟨w, Finset.mem_insert_of_mem hws, inf_eq_right.mpr hwa⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, by simp⟩

/-- Non-domain, non-prime intended-domain witness on $H = \mathbb{Z}/8\mathbb{Z}$: $\mathbb{Z}/8
\mathbb{Z}$ is not an integral domain, satisfies the finite annihilator condition, and its nonzero
non-prime ideal $4\mathbb{Z}/8\mathbb{Z}$ is an $S$-$r$-ideal for
$S = (\mathbb{Z}/8\mathbb{Z})^\times$ whose polynomial extension $(4\mathbb{Z}/8\mathbb{Z})[X]$ is
a $C(S)$-$r$-ideal in $(\mathbb{Z}/8\mathbb{Z})[X]$. -/
theorem hasFiniteAnnihilatorCondition_and_isSRIdeal_zmod_eight :
    ¬ IsDomain (ZMod 8) ∧
      HasFiniteAnnihilatorCondition (ZMod 8) ∧
      ¬ (Ideal.span {(4 : ZMod 8)}).IsPrime ∧
      Ideal.span {(4 : ZMod 8)} ≠ ⊥ ∧
      IsSRIdeal (IsUnit.submonoid (ZMod 8)) (Ideal.span {(4 : ZMod 8)}) ∧
      IsSRIdeal ((IsUnit.submonoid (ZMod 8)).map Polynomial.C.toMonoidHom)
        ((Ideal.span {(4 : ZMod 8)}).map Polynomial.C) := by
  let A : Ideal (ZMod 8) := Ideal.span {(4 : ZMod 8)}
  let S : Submonoid (ZMod 8) := IsUnit.submonoid (ZMod 8)
  have hnot_dom : ¬ IsDomain (ZMod 8) := by
    intro hdom
    have hmul : (2 : ZMod 8) * 4 = 0 := by decide
    rcases mul_eq_zero.mp hmul with h2 | h4
    · revert h2; decide
    · revert h4; decide
  have hfac : HasFiniteAnnihilatorCondition (ZMod 8) := hasFiniteAnnihilatorCondition_zmod_eight
  have h2notA : (2 : ZMod 8) ∉ A := by
    intro h2
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2
    revert k hk; decide
  have hnot_prime : ¬ A.IsPrime := by
    intro hprime
    have h22 : (2 : ZMod 8) * 2 ∈ A := by
      have h4 : (2 : ZMod 8) * 2 = 4 := by decide
      rw [h4]
      exact Ideal.mem_span_singleton_self 4
    exact (hprime.mem_or_mem h22).elim h2notA h2notA
  have hne_bot : A ≠ ⊥ := by
    intro hbot
    have h4 : (4 : ZMod 8) ∈ (⊥ : Ideal (ZMod 8)) := hbot ▸ Ideal.mem_span_singleton_self 4
    rw [Ideal.mem_bot] at h4
    revert h4; decide
  have hdisj : Disjoint (A : Set (ZMod 8)) S := by
    rw [Set.disjoint_left]
    intro u huA huS
    change u ∈ IsUnit.submonoid (ZMod 8) at huS
    rw [IsUnit.mem_submonoid_iff] at huS
    have htop : A = ⊤ := A.eq_top_of_isUnit_mem huA huS
    exact h2notA (htop ▸ Submodule.mem_top)
  have hA_sr : IsSRIdeal S A := by
    rw [isSRIdeal_iff_nonZeroDivisors]
    refine ⟨hdisj, 1, S.one_mem, fun w z hwz hw ↦ ?_⟩
    rw [one_mul]
    have huw : IsUnit w :=
      (isUZRing_iff_forall_mem_nonZeroDivisors.mp (isUZRing_of_finite (H := ZMod 8))) w hw
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp huw
    have hvz : v * (w * z) ∈ A := A.mul_mem_left v hwz
    rwa [← mul_assoc, hv, one_mul] at hvz
  have hAx_sr : IsSRIdeal (S.map Polynomial.C.toMonoidHom) (A.map Polynomial.C) :=
    (hfac.isSRIdeal_iff_map_C S A).mp hA_sr
  exact ⟨hnot_dom, hfac, hnot_prime, hne_bot, hA_sr, hAx_sr⟩

end SUZRingCorollaryAndWitnesses

end Papers.arxiv_2505_19198
