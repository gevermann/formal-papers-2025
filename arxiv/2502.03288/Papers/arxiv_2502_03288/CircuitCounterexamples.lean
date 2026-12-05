module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.CircuitSOS

/-!
# Single-Circuit SOS Characterization, Erratum 4 Counterexamples, and Repaired Corollary 3
(`arXiv:2502.03288`, Section 2.3)

This module formalizes:
- Single-circuit SOS characterization via the maximal even-children mediated set
  (`single_circuit_isSumSq_iff`, Iliman–de Wolff 2016 Theorem 5.2 / Hartzer et al. 2022
  Theorem 3.9), proved entirely under standard Lean axioms.
- Repaired Corollary 3 (`sonc_isSumSq_of_mem_maxEvenMediatedSet`): sufficiency for arbitrary
  finite $\mathcal{B}$ using the maximal even-children $\mathcal{A}$-mediated set.
- Counterexample 4a (`motzkin_counterexample_unrestricted`): the Motzkin polynomial
  $M(x,y) = 1 + x^4 y^2 + x^2 y^4 - 3 x^2 y^2$, disproving literal Corollary 3 (`th:sossonc`)
  when `(D-MaxMGP)` is solved over unrestricted $\mathbb{Z}^d$-mediated graphs.
- Counterexample 4b (`multicircuit_sonc_counterexample`): a two-circuit SONC polynomial
  $f = f_1 + f_2$ that is SOS even though $(1,1) \notin (2\mathbb{N})^2$ lies outside the
  maximal even-children $\mathcal{A}$-mediated set, disproving the necessity direction of
  literal Corollary 3 for $|\mathcal{B}| \ge 2$.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### Single-Circuit SOS ↔ Maximal Even-Children Mediated Set -/

private theorem isSumSq_sq {R : Type*} [CommSemiring R] (p : R) : IsSumSq (p ^ 2) := by
  rw [sq]; exact IsSumSq.mul_self p

private theorem isSumSq_iff_exists_fin_sum_sq {R : Type*} [CommSemiring R] {x : R} :
    IsSumSq x ↔ ∃ (m : ℕ) (g : Fin m → R), x = ∑ r : Fin m, (g r) ^ 2 := by
  constructor
  · intro hx
    induction hx with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | @sq_add a s _ ih =>
      rcases ih with ⟨m, g, rfl⟩
      refine ⟨m + 1, Fin.cons a g, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, sq]
      simp [Fin.cons_succ]
  · rintro ⟨m, g, rfl⟩
    exact isSumSq_finset_sum Finset.univ _ fun r _ => isSumSq_sq (g r)

/-- Forward necessity (Iliman–de Wolff 2016 Thm 5.2 / Hartzer et al. 2022 Thm 3.9):
if a circuit polynomial $f = \sum_j c_j \mathbf{x}^{\alpha(j)} + c \mathbf{x}^\beta$ with
$c \neq 0$ and $\beta \notin \mathcal{A}$ is a sum of squares, and it is not the trivial case
($\beta$ even and $c > 0$), then $\beta$ belongs to an even-children $\mathcal{A}$-mediated set. -/
theorem exists_isEvenMediatedSet_of_isSumSq {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {c_α : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {c : ℝ}
    (hc_ne : c ≠ 0)
    (hβ_notA : natToReal β ∉ Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j)))
    (hsos : IsSumSq (circuitPoly α c_α β c))
    (hnot_pos : ¬ (IsEvenExp β ∧ 0 < c)) :
    ∃ V : Finset (Fin d → ℝ),
      IsEvenMediatedSet (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) V ∧
      natToReal β ∈ V := by
  classical
  let A := Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))
  rcases isSumSq_iff_exists_fin_sum_sq.mp hsos with ⟨m, g, hfg⟩
  let S : Finset (Fin d → ℕ) :=
    Finset.univ.biUnion fun r : Fin m => (g r).support.image Finsupp.equivFunOnFinite
  let V₀ : Finset (Fin d → ℝ) := A ∪ S.image (fun γ => natToReal (2 • γ))
  let V : Finset (Fin d → ℝ) := insert (natToReal β) V₀
  have hmem_S : ∀ (r : Fin m) (p : Fin d →₀ ℕ),
      (g r).coeff p ≠ 0 → Finsupp.equivFunOnFinite p ∈ S := fun r p hp =>
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_image.mpr ⟨p, MvPolynomial.mem_support_iff.mpr hp, rfl⟩⟩
  have hcoeff_sum : ∀ δ : Fin d → ℕ,
      (circuitPoly α c_α β c).coeff (natToFinsupp δ) =
        ∑ r : Fin m, ∑ p ∈ Finset.antidiagonal (natToFinsupp δ),
          (g r).coeff p.1 * (g r).coeff p.2 := by
    intro δ
    rw [hfg, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, MvPolynomial.coeff_mul]
  have hcoeff_f : ∀ δ : Fin d → ℕ, natToReal δ ∉ A →
      (circuitPoly α c_α β c).coeff (natToFinsupp δ) = if δ = β then c else 0 := by
    intro δ hδA
    rw [circuitPoly_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
    have hsum0 : ∑ j : Fin (d + 1),
        (MvPolynomial.C (c_α j) * monom (α j)).coeff (natToFinsupp δ) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, coeff_monom]
      have hne : α j ≠ δ := by
        intro heq
        exact hδA (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, congrArg natToReal heq⟩)
      simp [hne]
    rw [hsum0, zero_add, MvPolynomial.coeff_C_mul, coeff_monom]
    by_cases h : β = δ
    · subst h; simp
    · simp [h, Ne.symm h]
  let G : GeoDigraph d := {
    vertices := V
    digraph := ⟨fun u w =>
      u ∈ V \ A ∧ w ∈ V ∧ 2 • u - w ∈ V ∧ w ≠ u ∧
      w ∈ evenIntLattice d ∧ 2 • u - w ∈ evenIntLattice d⟩
    adj_mem := fun _ _ h => ⟨(Finset.mem_sdiff.mp h.1).1, h.2.1⟩
    loopless := by
      rw [Digraph.isLoopless_iff]
      intro v h
      exact h.2.2.2.1 rfl
  }
  refine ⟨V, isEvenMediatedSet_iff.mpr ⟨G, ?_, rfl⟩, Finset.mem_insert_self _ _⟩
  rw [isEvenMediatedGraph_iff, isMediatedGraph_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [G, Finset.mem_coe, V, V₀, A, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image] at hv
    rcases hv with rfl | ⟨j, _, rfl⟩ | ⟨γ, _, rfl⟩
    · exact natToReal_mem_intLattice β
    · exact natToReal_mem_intLattice (α j)
    · exact natToReal_mem_intLattice (2 • γ)
  · intro a ha
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
  · intro u hu
    have huV : u ∈ V := (Finset.mem_sdiff.mp hu).1
    have huA : u ∉ A := (Finset.mem_sdiff.mp hu).2
    have hsym : ∀ w ∈ G.outNeighbors u, 2 • u - w ∈ G.outNeighbors u := by
      intro w hw
      rw [G.mem_outNeighbors_iff] at hw ⊢
      have hinv : 2 • u - (2 • u - w) = w := by
        ext k; simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]; ring
      have hne : 2 • u - w ≠ u := by
        intro heq
        apply hw.2.2.2.1
        ext k
        have hk := congrFun heq k
        simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hk
        linarith
      exact ⟨hw.1, hw.2.2.1, hinv.symm ▸ hw.2.1, hne, hw.2.2.2.2.2, hinv.symm ▸ hw.2.2.2.2.1⟩
    refine ⟨?_, hsym⟩
    have hpair_to_nb : ∀ {δ : Fin d → ℕ}, natToReal δ = u →
        (∃ (r : Fin m) (p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)),
          p ∈ Finset.antidiagonal (natToFinsupp δ) ∧ p.1 ≠ p.2 ∧
          (g r).coeff p.1 * (g r).coeff p.2 ≠ 0) →
        (G.outNeighbors u).Nonempty := by
      rintro δ rfl ⟨r, ⟨p₁, p₂⟩, hp_mem, hp_ne, hp_nz⟩
      have h1_nz : (g r).coeff p₁ ≠ 0 := left_ne_zero_of_mul hp_nz
      have h2_nz : (g r).coeff p₂ ≠ 0 := right_ne_zero_of_mul hp_nz
      let γ₁ := Finsupp.equivFunOnFinite p₁
      let γ₂ := Finsupp.equivFunOnFinite p₂
      have hγ₁S : γ₁ ∈ S := hmem_S r p₁ h1_nz
      have hγ₂S : γ₂ ∈ S := hmem_S r p₂ h2_nz
      have hadd_p : p₁ + p₂ = natToFinsupp δ := Finset.mem_antidiagonal.mp hp_mem
      have hadd : γ₁ + γ₂ = δ := by
        ext k
        simpa [γ₁, γ₂] using congrArg (fun f : Fin d →₀ ℕ => f k) hadd_p
      have h2mid : 2 • natToReal δ - natToReal (2 • γ₁) = natToReal (2 • γ₂) := by
        ext k
        have hk := congrFun hadd k
        simp only [Pi.add_apply] at hk
        simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, natToReal_apply]
        have : (γ₁ k : ℝ) + (γ₂ k : ℝ) = (δ k : ℝ) := by exact_mod_cast hk
        push_cast
        linarith
      have hne_u : natToReal (2 • γ₁) ≠ natToReal δ := by
        intro heq
        apply hp_ne
        have hnat_eq : 2 • γ₁ = δ := natToReal_injective d heq
        have hγeq : γ₁ = γ₂ := by
          ext k
          have h1 := congrFun hadd k
          have h2 := congrFun hnat_eq k
          simp only [Pi.add_apply, two_nsmul] at h1 h2
          omega
        exact Finsupp.equivFunOnFinite.injective hγeq
      have hw1V : natToReal (2 • γ₁) ∈ V :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγ₁S))
      have hw2V : natToReal (2 • γ₂) ∈ V :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγ₂S))
      have hw1_ev : natToReal (2 • γ₁) ∈ evenIntLattice d :=
        isEvenExp_iff_mem_evenIntLattice.mp (isEvenExp_iff.mpr fun k => ⟨γ₁ k, by simp [two_mul]⟩)
      have hw2_ev : natToReal (2 • γ₂) ∈ evenIntLattice d :=
        isEvenExp_iff_mem_evenIntLattice.mp (isEvenExp_iff.mpr fun k => ⟨γ₂ k, by simp [two_mul]⟩)
      refine ⟨natToReal (2 • γ₁), G.mem_outNeighbors_iff.mpr ?_⟩
      exact ⟨hu, hw1V, h2mid ▸ hw2V, hne_u, hw1_ev, h2mid ▸ hw2_ev⟩
    by_cases huV₀ : u ∈ V₀
    · rcases Finset.mem_image.mp ((Finset.mem_union.mp huV₀).resolve_left huA) with ⟨γ, hγS, rfl⟩
      apply hpair_to_nb rfl
      by_contra hno_off
      push Not at hno_off
      have hdiag_only : ∀ r : Fin m,
          ∑ p ∈ Finset.antidiagonal (natToFinsupp (2 • γ)),
            (g r).coeff p.1 * (g r).coeff p.2 = ((g r).coeff (natToFinsupp γ)) ^ 2 := by
        intro r
        rw [Finset.sum_eq_single (natToFinsupp γ, natToFinsupp γ)]
        · rw [sq]
        · intro p hp hne
          have h12 : p.1 ≠ p.2 := by
            intro heq
            apply hne
            have hadd : p.1 + p.2 = natToFinsupp (2 • γ) := Finset.mem_antidiagonal.mp hp
            have hp1 : p.1 = natToFinsupp γ := by
              ext k
              have hk := congrArg (fun f : Fin d →₀ ℕ => f k) hadd
              simp only [Finsupp.coe_add, Pi.add_apply, natToFinsupp_apply, two_nsmul] at hk ⊢
              have h12k : p.1 k = p.2 k := congrArg (fun f : Fin d →₀ ℕ => f k) heq
              omega
            exact Prod.ext hp1 (heq ▸ hp1)
          exact hno_off r p hp h12
        · intro hnotmem
          exfalso
          apply hnotmem
          rw [Finset.mem_antidiagonal]
          ext k; simp only [Finsupp.coe_add, Pi.add_apply, natToFinsupp_apply, two_nsmul]
      have hsum_pos : 0 < ∑ r : Fin m, ((g r).coeff (natToFinsupp γ)) ^ 2 := by
        rcases Finset.mem_biUnion.mp hγS with ⟨r₀, _, hr₀⟩
        rcases Finset.mem_image.mp hr₀ with ⟨p₀, hp₀, hp₀_eq⟩
        have hp₀_is : p₀ = natToFinsupp γ := by
          ext k; rw [natToFinsupp_apply]; exact congrFun hp₀_eq k
        have hnz : (g r₀).coeff (natToFinsupp γ) ≠ 0 :=
          hp₀_is ▸ MvPolynomial.mem_support_iff.mp hp₀
        exact Finset.sum_pos' (fun r _ => sq_nonneg _)
          ⟨r₀, Finset.mem_univ r₀, sq_pos_of_ne_zero hnz⟩
      have hf_eq := hcoeff_sum (2 • γ)
      simp_rw [hdiag_only] at hf_eq
      rw [hcoeff_f (2 • γ) huA] at hf_eq
      split_ifs at hf_eq with h2β
      · have hβ_ev : IsEvenExp β := by
          rw [← h2β]; exact isEvenExp_iff.mpr fun k => ⟨γ k, by simp [two_mul]⟩
        have hc_le : c ≤ 0 := not_lt.mp fun hpos => hnot_pos ⟨hβ_ev, hpos⟩
        linarith
      · linarith
    · have hu_eq : u = natToReal β := (Finset.mem_insert.mp huV).resolve_right huV₀
      subst hu_eq
      apply hpair_to_nb rfl
      by_contra hno_off
      push Not at hno_off
      have hall_zero : ∀ r : Fin m,
          ∑ p ∈ Finset.antidiagonal (natToFinsupp β),
            (g r).coeff p.1 * (g r).coeff p.2 = 0 := by
        intro r
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases h12 : p.1 = p.2
        · by_contra hnz
          have h1_nz : (g r).coeff p.1 ≠ 0 := left_ne_zero_of_mul hnz
          let γ := Finsupp.equivFunOnFinite p.1
          have hγS : γ ∈ S := hmem_S r p.1 h1_nz
          have h2γ : 2 • γ = β := by
            ext k
            have hadd := congrArg (fun f : Fin d →₀ ℕ => f k) (Finset.mem_antidiagonal.mp hp)
            have h12k := congrArg (fun f : Fin d →₀ ℕ => f k) h12
            simp only [Finsupp.coe_add, Pi.add_apply, natToFinsupp_apply] at hadd
            simp only [two_nsmul, Pi.add_apply, γ, Finsupp.equivFunOnFinite_apply]
            omega
          exact huV₀ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨γ, hγS, congrArg natToReal h2γ⟩))
        · exact hno_off r p hp h12
      have hf_eq := hcoeff_sum β
      simp_rw [hall_zero, Finset.sum_const_zero] at hf_eq
      rw [hcoeff_f β hβ_notA] at hf_eq
      simp only [↓reduceIte] at hf_eq
      exact hc_ne hf_eq
  · intro u _ w hw
    exact (G.mem_outNeighbors_iff.mp hw).2.2.2.2.1

/-- Single-circuit SOS characterization (Iliman–de Wolff 2016 Theorem 5.2; Hartzer et al. 2022
Theorem 3.9): a nonnegative circuit polynomial $f$ with $c \neq 0$ is a sum of squares if and
only if $\beta$ belongs to the maximal even-children $\mathcal{A}$-mediated set $V_{\max}$ or
$\beta \in (2\mathbb{N})^d$ with $c > 0$. -/
theorem single_circuit_isSumSq_iff {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)} {c_α lam : Fin (d + 1) → ℝ} {β : Fin d → ℕ} {c : ℝ}
    {V_max : Finset (Fin d → ℝ)}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ j, 0 < c_α j) (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin (d + 1), lam j = 1)
    (hlam_eq : ∑ j : Fin (d + 1), lam j • natToReal (α j) = natToReal β)
    (hc_ne : c ≠ 0)
    (hnonneg : if IsEvenExp β then -circuitNumber c_α lam ≤ c else |c| ≤ circuitNumber c_α lam)
    (hVmax : IsMaxEvenMediatedSet
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) V_max) :
    IsSumSq (circuitPoly α c_α β c) ↔ (natToReal β ∈ V_max ∨ (IsEvenExp β ∧ 0 < c)) := by
  let A := Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))
  have hVmax' := isMaxEvenMediatedSet_iff.mp hVmax
  constructor
  · intro hsos
    by_cases hpos : IsEvenExp β ∧ 0 < c
    · exact Or.inr hpos
    · left
      by_cases hβA : natToReal β ∈ A
      · rcases isEvenMediatedSet_iff.mp hVmax'.1 with ⟨G, hG, hGV⟩
        have hAV : A ⊆ V_max :=
          hGV ▸ (isMediatedGraph_iff.mp (isEvenMediatedGraph_iff.mp hG).1).2.1
        exact hAV hβA
      · rcases exists_isEvenMediatedSet_of_isSumSq hc_ne hβA hsos hpos with ⟨V, hV, hβV⟩
        exact hVmax'.2 V hV hβV
  · rintro (hmem | ⟨hβ_even, hc0⟩)
    · rcases isEvenMediatedSet_iff.mp hVmax'.1 with ⟨G, hG, hGV⟩
      exact circuitPoly_isSumSq_of_isEvenMediatedGraph haff hα_even hc_pos hlam_pos hlam_sum
        hlam_eq hnonneg hG (hGV ▸ hmem)
    · rw [circuitPoly_def]
      refine IsSumSq.add (isSumSq_finset_sum Finset.univ _ fun j _ => ?_) ?_
      · rw [← monom_halfExp_sq (hα_even j)]
        exact isSumSq_C_mul_sq (le_of_lt (hc_pos j)) _
      · rw [← monom_halfExp_sq hβ_even]
        exact isSumSq_C_mul_sq (le_of_lt hc0) _

/-- Repaired Corollary 3 (sufficiency for arbitrary finite $\mathcal{B}$): if $f = \sum_{\beta \in
\mathcal{B}} f_\beta$ is a SONC polynomial supported on $\mathcal{A} \cup \mathcal{B}$ and for
every $\beta \in \mathcal{B}$ either $\beta$ belongs to the maximal even-children
$\mathcal{A}$-mediated set $V_{\max}$ or ($\beta \in (2\mathbb{N})^d$ and $c_\beta > 0$), then
$f$ is a sum of squares. -/
theorem sonc_isSumSq_of_mem_maxEvenMediatedSet {d : ℕ}
    {α : Fin (d + 1) → (Fin d → ℕ)}
    (B : Finset (Fin d → ℕ))
    (c_α lam : (Fin d → ℕ) → Fin (d + 1) → ℝ)
    (c : (Fin d → ℕ) → ℝ)
    {V_max : Finset (Fin d → ℝ)}
    (haff : AffineIndependent ℝ (fun j : Fin (d + 1) => natToReal (α j)))
    (hα_even : ∀ j, IsEvenExp (α j))
    (hc_pos : ∀ b ∈ B, ∀ j, 0 < c_α b j)
    (hlam_pos : ∀ b ∈ B, ∀ j, 0 < lam b j)
    (hlam_sum : ∀ b ∈ B, ∑ j : Fin (d + 1), lam b j = 1)
    (hlam_eq : ∀ b ∈ B, ∑ j : Fin (d + 1), lam b j • natToReal (α j) = natToReal b)
    (hnonneg : ∀ b ∈ B,
      if IsEvenExp b then -circuitNumber (c_α b) (lam b) ≤ c b
      else |c b| ≤ circuitNumber (c_α b) (lam b))
    (hVmax : IsMaxEvenMediatedSet
      (Finset.univ.image (fun j : Fin (d + 1) => natToReal (α j))) V_max)
    (hcond : ∀ b ∈ B, natToReal b ∈ V_max ∨ (IsEvenExp b ∧ 0 < c b)) :
    IsSumSq (∑ b ∈ B, circuitPoly α (c_α b) b (c b)) := by
  refine isSumSq_finset_sum B _ fun b hb => ?_
  rcases hcond b hb with hmem | ⟨hb_even, hc0⟩
  · rcases isEvenMediatedSet_iff.mp (isMaxEvenMediatedSet_iff.mp hVmax).1 with ⟨G, hG, hGV⟩
    exact circuitPoly_isSumSq_of_isEvenMediatedGraph haff hα_even (hc_pos b hb) (hlam_pos b hb)
      (hlam_sum b hb) (hlam_eq b hb) (hnonneg b hb) hG (hGV ▸ hmem)
  · rw [circuitPoly_def]
    refine IsSumSq.add (isSumSq_finset_sum Finset.univ _ fun j _ => ?_) ?_
    · rw [← monom_halfExp_sq (hα_even j)]
      exact isSumSq_C_mul_sq (le_of_lt (hc_pos b hb j)) _
    · rw [← monom_halfExp_sq hb_even]
      exact isSumSq_C_mul_sq (le_of_lt hc0) _

/-! ### Erratum 4 Counterexamples to Literal Corollary 3 (`th:sossonc`) -/

/-- Support exponents $\mathcal{A} = \{(0,0), (4,2), (2,4)\}$ of the Motzkin circuit. -/
def motzkinAlpha : Fin 3 → (Fin 2 → ℕ) :=
  ![![0, 0], ![4, 2], ![2, 4]]

/-- The Motzkin base set $\mathcal{A} = \{(0,0), (4,2), (2,4)\} \subset \mathbb{R}^2$. -/
noncomputable def motzkinBase : Finset (Fin 2 → ℝ) :=
  Finset.univ.image (fun j : Fin 3 => natToReal (motzkinAlpha j))

/-- The Motzkin polynomial $M(x,y) = 1 + x^4 y^2 + x^2 y^4 - 3 x^2 y^2$. -/
noncomputable def motzkinPoly : MvPolynomial (Fin 2) ℝ :=
  circuitPoly motzkinAlpha ![1, 1, 1] ![2, 2] (-3)

private theorem motzkinBase_eq :
    motzkinBase = {pt2 0 0, pt2 4 2, pt2 2 4} := by
  ext v
  simp only [motzkinBase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; ext i; fin_cases i <;> simp [motzkinAlpha]
    · right; left; ext i; fin_cases i <;> simp [motzkinAlpha]
    · right; right; ext i; fin_cases i <;> simp [motzkinAlpha]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by ext i; fin_cases i <;> simp [motzkinAlpha]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [motzkinAlpha]⟩
    · exact ⟨2, by ext i; fin_cases i <;> simp [motzkinAlpha]⟩

private theorem motzkinAlpha_affineIndependent :
    AffineIndependent ℝ (fun j : Fin 3 => natToReal (motzkinAlpha j)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  have hx := congrFun hg 0
  have hy := congrFun hg 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
    Pi.zero_apply] at hx hy
  have h1 : (⟨1, by decide⟩ : {j : Fin 3 // j ≠ 0}) ≠ ⟨2, by decide⟩ := by decide
  have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · simp
    · simp
  rw [huniv, Finset.sum_pair h1] at hx hy
  simp only [natToReal_apply, motzkinAlpha] at hx hy
  norm_num at hx hy
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  rcases i with ⟨j, hj⟩
  fin_cases j
  · exact absurd rfl hj
  · exact hg1
  · exact hg2

private theorem motzkinAlpha_even : ∀ j : Fin 3, IsEvenExp (motzkinAlpha j) := by
  intro j
  rw [isEvenExp_iff]
  intro i
  fin_cases j <;> fin_cases i <;> decide

/-- Classification of even lattice points in $\mathrm{conv}\{(0,0),(4,2),(2,4)\}$: the only such
points are the three vertices of $\mathcal{A}$ and $(2,2)$. -/
private theorem mem_motzkin_convexHull_even_iff {v : Fin 2 → ℝ}
    (hv_conv : v ∈ convexHull ℝ (motzkinBase : Set (Fin 2 → ℝ)))
    (hv_even : v ∈ evenIntLattice 2) :
    v = pt2 0 0 ∨ v = pt2 4 2 ∨ v = pt2 2 4 ∨ v = pt2 2 2 := by
  rw [motzkinBase_eq, Finset.convexHull_eq] at hv_conv
  rcases hv_conv with ⟨w, hw0, hw1, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hv_even ⊢
  have hw00 : 0 ≤ w (pt2 0 0) := hw0 _ (by simp)
  have hw42 : 0 ≤ w (pt2 4 2) := hw0 _ (by simp)
  have hw24 : 0 ≤ w (pt2 2 4) := hw0 _ (by simp)
  have h12 : pt2 0 0 ≠ pt2 4 2 := by intro h; rw [pt2_eq_iff] at h; norm_num at h
  have h13 : pt2 0 0 ≠ pt2 2 4 := by intro h; rw [pt2_eq_iff] at h; norm_num at h
  have h23 : pt2 4 2 ≠ pt2 2 4 := by intro h; rw [pt2_eq_iff] at h; norm_num at h
  have hsum_w : w (pt2 0 0) + w (pt2 4 2) + w (pt2 2 4) = 1 := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton] at hw1
    linarith
  have hv0 : (∑ a ∈ ({pt2 0 0, pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)), w a • a) 0 =
      4 * w (pt2 4 2) + 2 * w (pt2 2 4) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp; ring
  have hv1 : (∑ a ∈ ({pt2 0 0, pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)), w a • a) 1 =
      2 * w (pt2 4 2) + 4 * w (pt2 2 4) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp; ring
  rcases (mem_evenIntLattice_iff.mp hv_even) 0 with ⟨a, ha⟩
  rcases (mem_evenIntLattice_iff.mp hv_even) 1 with ⟨b, hb⟩
  simp only [id_eq] at ha hb ⊢
  rw [hv0] at ha
  rw [hv1] at hb
  have ha0 : (0 : ℤ) ≤ a := by
    have : (0 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast this
  have hb0 : (0 : ℤ) ≤ b := by
    have : (0 : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast this
  have hab3 : a + b ≤ 3 := by
    have : ((a + b : ℤ) : ℝ) ≤ 3 := by push_cast; linarith
    exact_mod_cast this
  have h2ab : b ≤ 2 * a := by
    have : (b : ℝ) ≤ ((2 * a : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h2ba : a ≤ 2 * b := by
    have : (a : ℝ) ≤ ((2 * b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; ext i; fin_cases i <;> simp [hv0, hv1, ha, hb]
  · right; left; ext i; fin_cases i
    · simp [hv0, ha]; norm_num
    · simp [hv1, hb]
  · right; right; left; ext i; fin_cases i
    · simp [hv0, ha]
    · simp [hv1, hb]; norm_num
  · right; right; right; ext i; fin_cases i <;> simp [hv0, hv1, ha, hb]

private theorem motzkin_not_mem_evenMediatedGraph {G : GeoDigraph 2}
    (hG : IsEvenMediatedGraph motzkinBase G) :
    pt2 2 2 ∉ G.vertices ∧ pt2 1 1 ∉ G.vertices := by
  have hGeven := isEvenMediatedGraph_iff.mp hG
  have hGmed := hGeven.1
  have hGmed' := isMediatedGraph_iff.mp hGmed
  have h22_notA : pt2 2 2 ∉ motzkinBase := by
    rw [motzkinBase_eq]; simp [pt2_eq_iff]
  have h22 : pt2 2 2 ∉ G.vertices := by
    intro hmem
    have hsdiff : pt2 2 2 ∈ G.vertices \ motzkinBase := Finset.mem_sdiff.mpr ⟨hmem, h22_notA⟩
    rcases (hGmed'.2.2 (pt2 2 2) hsdiff).1 with ⟨w, hw⟩
    have hw' : 2 • pt2 2 2 - w ∈ G.outNeighbors (pt2 2 2) := (hGmed'.2.2 _ hsdiff).2 w hw
    have hw_ne : w ≠ pt2 2 2 := fun h => G.not_mem_outNeighbors_self _ (h ▸ hw)
    have hw_cl := mem_motzkin_convexHull_even_iff
      (isMediatedGraph_vertices_subset_convexHull hGmed (G.outNeighbors_subset_vertices _ hw))
      (hGeven.2 _ hsdiff w hw)
    have hw'_cl := mem_motzkin_convexHull_even_iff
      (isMediatedGraph_vertices_subset_convexHull hGmed (G.outNeighbors_subset_vertices _ hw'))
      (hGeven.2 _ hsdiff _ hw')
    rcases hw_cl with rfl | rfl | rfl | rfl
    · rcases hw'_cl with h | h | h | h <;>
        (have h0 := congrFun h 0; have h1 := congrFun h 1;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
         linarith)
    · rcases hw'_cl with h | h | h | h <;>
        (have h0 := congrFun h 0; have h1 := congrFun h 1;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
         linarith)
    · rcases hw'_cl with h | h | h | h <;>
        (have h0 := congrFun h 0; have h1 := congrFun h 1;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
         linarith)
    · exact hw_ne rfl
  refine ⟨h22, ?_⟩
  intro hmem
  have h11_notA : pt2 1 1 ∉ motzkinBase := by
    rw [motzkinBase_eq]; simp [pt2_eq_iff]
  have hsdiff : pt2 1 1 ∈ G.vertices \ motzkinBase := Finset.mem_sdiff.mpr ⟨hmem, h11_notA⟩
  rcases (hGmed'.2.2 (pt2 1 1) hsdiff).1 with ⟨w, hw⟩
  have hw' : 2 • pt2 1 1 - w ∈ G.outNeighbors (pt2 1 1) := (hGmed'.2.2 _ hsdiff).2 w hw
  have hw_cl := mem_motzkin_convexHull_even_iff
    (isMediatedGraph_vertices_subset_convexHull hGmed (G.outNeighbors_subset_vertices _ hw))
    (hGeven.2 _ hsdiff w hw)
  have hw'_V : 2 • pt2 1 1 - w ∈ G.vertices := G.outNeighbors_subset_vertices _ hw'
  have hw'_cl := mem_motzkin_convexHull_even_iff
    (isMediatedGraph_vertices_subset_convexHull hGmed hw'_V)
    (hGeven.2 _ hsdiff _ hw')
  rcases hw_cl with rfl | rfl | rfl | rfl
  · have h22_eq : 2 • pt2 1 1 - pt2 0 0 = pt2 2 2 := by
      ext i; fin_cases i <;> simp
    exact h22 (h22_eq ▸ hw'_V)
  · rcases hw'_cl with h | h | h | h <;>
      (have h0 := congrFun h 0; have h1 := congrFun h 1;
       simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
       linarith)
  · rcases hw'_cl with h | h | h | h <;>
      (have h0 := congrFun h 0; have h1 := congrFun h 1;
       simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
       linarith)
  · exact h22 (G.outNeighbors_subset_vertices _ hw)

/-- Counterexample 4a (Motzkin polynomial — disproving literal Corollary 3 under unrestricted
$\mathbb{Z}^d$-mediated graphs):
1. $M(x,y) = 1 + x^4 y^2 + x^2 y^4 - 3 x^2 y^2$ is a globally nonnegative circuit polynomial.
2. $(2,2)$ belongs to a reduced $\mathbb{Z}^2$-mediated graph for $\mathcal{A} =
\{(0,0),(4,2),(2,4)\}$ (and hence to the maximal $\mathbb{Z}^2$-mediated set).
3. Yet $M$ is NOT a sum of squares. -/
theorem motzkin_counterexample_unrestricted :
    (∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x motzkinPoly) ∧
    (∃ G : GeoDigraph 2,
      IsReducedMediatedGraph (intLattice 2) motzkinBase G ∧
      natToReal ![2, 2] ∈ G.vertices) ∧
    ¬ IsSumSq motzkinPoly := by
  have hlam_pos : ∀ j : Fin 3, (0 : ℝ) < (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hlam_sum : ∑ j : Fin 3, (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  have hlam_eq : ∑ j : Fin 3,
      (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j • natToReal (motzkinAlpha j) =
      natToReal ![2, 2] := by
    ext i; fin_cases i <;>
      simp [Fin.sum_univ_three, motzkinAlpha] <;> norm_num
  have hΘ : circuitNumber (d := 2) ![1, 1, 1] ![1 / 3, 1 / 3, 1 / 3] = 3 := by
    rw [circuitNumber_def]
    change ∏ j : Fin 3, ((![1, 1, 1] : Fin 3 → ℝ) j / (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j) ^
      ((![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j) = 3
    rw [Fin.prod_univ_three]
    norm_num
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have h22_even : IsEvenExp ![2, 2] := by
    rw [isEvenExp_iff]; intro i; fin_cases i <;> decide
  have hnn : ∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x motzkinPoly := by
    rw [motzkinPoly, circuitPoly_nonneg_iff motzkinAlpha_affineIndependent motzkinAlpha_even
      (fun j => by fin_cases j <;> norm_num) hlam_pos hlam_sum hlam_eq]
    rw [ite_eq_left_iff.mpr (fun h => absurd h22_even h), hΘ]
  have hgraph : ∃ G : GeoDigraph 2,
      IsReducedMediatedGraph (intLattice 2) motzkinBase G ∧ natToReal ![2, 2] ∈ G.vertices := by
    let triples : List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      [ (pt2 3 3, pt2 4 2, pt2 2 4),
        (pt2 2 2, pt2 1 1, pt2 3 3),
        (pt2 1 1, pt2 0 0, pt2 2 2) ]
    have hclosed : ∀ t ∈ triples,
        t.2.1 ∈ motzkinBase ∪ (triples.map Prod.fst).toFinset ∧
        t.2.2 ∈ motzkinBase ∪ (triples.map Prod.fst).toFinset := by
      intro t ht
      rw [motzkinBase_eq]
      simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [triples]
    have hloopless : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 := by
      intro t ht
      simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h
    refine ⟨mkReducedGeoDigraph motzkinBase triples hclosed hloopless, ?_, ?_⟩
    · refine mkReducedGeoDigraph_isReducedMediatedGraph motzkinBase triples hclosed hloopless
        ?_ ?_ ?_ ?_ ?_ ?_
      · intro a ha
        rw [motzkinBase_eq] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · simpa using pt2_mem_intLattice 0 0
        · simpa using pt2_mem_intLattice 4 2
        · simpa using pt2_mem_intLattice 2 4
      · intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · simpa using pt2_mem_intLattice 3 3
        · simpa using pt2_mem_intLattice 2 2
        · simpa using pt2_mem_intLattice 1 1
      · intro t ht
        rw [motzkinBase_eq]
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> simp [pt2_eq_iff]
      · simp only [triples, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]
        norm_num
      · intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;>
          (ext i; fin_cases i <;> simp <;> norm_num)
      · intro t ht
        simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;>
          (intro h; rw [pt2_eq_iff] at h; norm_num at h)
    · have h22_eq : natToReal ![2, 2] = pt2 2 2 := by
        ext i; fin_cases i <;> simp
      rw [h22_eq, mkReducedGeoDigraph_vertices]
      simp [triples]
  have hnot_sos : ¬ IsSumSq motzkinPoly := by
    intro hsos
    have h22_eq : natToReal ![2, 2] = pt2 2 2 := by
      ext i; fin_cases i <;> simp
    have hnotA : natToReal ![2, 2] ∉ motzkinBase := by
      rw [h22_eq, motzkinBase_eq]; simp [pt2_eq_iff]
    rcases exists_isEvenMediatedSet_of_isSumSq (by norm_num : (-3 : ℝ) ≠ 0) hnotA hsos
        (by norm_num) with ⟨V, hV, h22V⟩
    rcases isEvenMediatedSet_iff.mp hV with ⟨G, hG, hGV⟩
    exact (motzkin_not_mem_evenMediatedGraph hG).1 (h22_eq ▸ hGV ▸ h22V)
  exact ⟨hnn, hgraph, hnot_sos⟩

/-- Counterexample 4b (multi-circuit SONC — disproving literal Corollary 3 even under
even-children mediated sets):
for $\mathcal{A} = \{(0,0),(4,2),(2,4)\}$ and $\mathcal{B} = \{(1,1),(2,2)\}$, the sum
$f = f_1 + f_2$ of two nonnegative circuit polynomials $f_1(x,y) = 2 + \tfrac12 x^4 y^2 +
\tfrac12 x^2 y^4 - 2 x y$ and $f_2(x,y) = 1 + \tfrac12 x^4 y^2 + \tfrac12 x^2 y^4 + 2 x^2 y^2$
is a sum of squares, yet $(1,1) \notin (2\mathbb{N})^2$ and $(1,1)$ does not belong to any
even-children $\mathcal{A}$-mediated set. -/
theorem multicircuit_sonc_counterexample :
    let f₁ := circuitPoly motzkinAlpha ![2, 1 / 2, 1 / 2] ![1, 1] (-2)
    let f₂ := circuitPoly motzkinAlpha ![1, 1 / 2, 1 / 2] ![2, 2] 2
    (∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x f₁) ∧
    (∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x f₂) ∧
    IsSumSq (f₁ + f₂) ∧
    ¬ IsEvenExp ![1, 1] ∧
    (∀ V_max : Finset (Fin 2 → ℝ),
      IsMaxEvenMediatedSet motzkinBase V_max → natToReal ![1, 1] ∉ V_max) := by
  intro f₁ f₂
  have h11_not_ev : ¬ IsEvenExp ![1, 1] := by
    intro h; exact absurd (isEvenExp_iff.mp h 0) (by decide)
  have hf1_nn : ∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x f₁ := by
    have hlam1_pos : ∀ j : Fin 3, (0 : ℝ) < (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) j := by
      intro j; fin_cases j <;> norm_num
    have hlam1_sum : ∑ j : Fin 3, (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) j = 1 := by
      simp [Fin.sum_univ_three]; norm_num
    have hlam1_eq : ∑ j : Fin 3,
        (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) j • natToReal (motzkinAlpha j) =
        natToReal ![1, 1] := by
      ext i; fin_cases i <;>
        simp [Fin.sum_univ_three, motzkinAlpha] <;> norm_num
    have hΘ1 : circuitNumber (d := 2) ![2, 1 / 2, 1 / 2] ![2 / 3, 1 / 6, 1 / 6] = 3 := by
      rw [circuitNumber_def]
      change ∏ j : Fin 3,
        ((![2, 1 / 2, 1 / 2] : Fin 3 → ℝ) j / (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) j) ^
          ((![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ) j) = 3
      rw [Fin.prod_univ_three]
      norm_num
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [show f₁ = circuitPoly motzkinAlpha ![2, 1 / 2, 1 / 2] ![1, 1] (-2) from rfl,
      circuitPoly_nonneg_iff motzkinAlpha_affineIndependent motzkinAlpha_even
        (fun j => by fin_cases j <;> norm_num) hlam1_pos hlam1_sum hlam1_eq]
    rw [ite_eq_right_iff.mpr (fun h => absurd h h11_not_ev), hΘ1]
    norm_num
  have hf2_nn : ∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x f₂ := by
    intro x
    have hval : MvPolynomial.eval x f₂ =
        1 + (1 / 2) * (x 0 ^ 4 * x 1 ^ 2) + (1 / 2) * (x 0 ^ 2 * x 1 ^ 4) +
          2 * (x 0 ^ 2 * x 1 ^ 2) := by
      rw [show f₂ = circuitPoly motzkinAlpha ![1, 1 / 2, 1 / 2] ![2, 2] 2 from rfl,
        circuitPoly_def, map_add, map_sum]
      simp only [map_mul, MvPolynomial.eval_C, eval_monom]
      change (∑ j : Fin 3, (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) j *
          ∏ i : Fin 2, x i ^ motzkinAlpha j i) +
          2 * ∏ i : Fin 2, x i ^ (![2, 2] : Fin 2 → ℕ) i = _
      rw [Fin.sum_univ_three]
      simp [Fin.prod_univ_two, motzkinAlpha]
    rw [hval]
    positivity
  have hsum_sos : IsSumSq (f₁ + f₂) := by
    have hid : f₁ + f₂ =
        (monom ![1, 1] - 1) ^ 2 +
        (MvPolynomial.C (Real.sqrt 2)) ^ 2 +
        (monom ![1, 1]) ^ 2 +
        (monom ![2, 1]) ^ 2 +
        (monom ![1, 2]) ^ 2 := by
      have hm11 : (monom ![1, 1]) ^ 2 = monom ![2, 2] := by
        rw [sq, ← monom_add]; congr 1; ext i; fin_cases i <;> decide
      have hm21 : (monom ![2, 1]) ^ 2 = monom ![4, 2] := by
        rw [sq, ← monom_add]; congr 1; ext i; fin_cases i <;> decide
      have hm12 : (monom ![1, 2]) ^ 2 = monom ![2, 4] := by
        rw [sq, ← monom_add]; congr 1; ext i; fin_cases i <;> decide
      have hsq2 : (MvPolynomial.C (Real.sqrt 2) : MvPolynomial (Fin 2) ℝ) ^ 2 =
          MvPolynomial.C 2 := by
        rw [← map_pow, Real.sq_sqrt (by norm_num)]
      have h00 : monom (![0, 0] : Fin 2 → ℕ) = 1 := by
        have : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
        rw [this, monom_zero]
      have hf1_exp : f₁ = MvPolynomial.C 2 + MvPolynomial.C (1 / 2) * monom ![4, 2] +
          MvPolynomial.C (1 / 2) * monom ![2, 4] + MvPolynomial.C (-2) * monom ![1, 1] := by
        simp only [f₁, circuitPoly_def]
        change (∑ j : Fin 3, MvPolynomial.C ((![2, 1 / 2, 1 / 2] : Fin 3 → ℝ) j) *
            monom (motzkinAlpha j)) + MvPolynomial.C (-2) * monom ![1, 1] = _
        rw [Fin.sum_univ_three]
        simp [motzkinAlpha, h00]
      have hf2_exp : f₂ = 1 + MvPolynomial.C (1 / 2) * monom ![4, 2] +
          MvPolynomial.C (1 / 2) * monom ![2, 4] + MvPolynomial.C 2 * monom ![2, 2] := by
        simp only [f₂, circuitPoly_def]
        change (∑ j : Fin 3, MvPolynomial.C ((![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) j) *
            monom (motzkinAlpha j)) + MvPolynomial.C 2 * monom ![2, 2] = _
        rw [Fin.sum_univ_three]
        simp [motzkinAlpha, h00]
      rw [hf1_exp, hf2_exp, hsq2, hm21, hm12]
      have hexp : (monom ![1, 1] - 1) ^ 2 =
          monom ![2, 2] - MvPolynomial.C 2 * monom ![1, 1] + 1 := by
        rw [sub_sq, hm11, one_pow, mul_one]
        simp only [map_ofNat]
      rw [hexp, hm11]
      have hhalf :
          (MvPolynomial.C (1 / 2) : MvPolynomial (Fin 2) ℝ) + MvPolynomial.C (1 / 2) = 1 := by
        rw [← map_add]; norm_num
      simp only [map_ofNat, map_neg]
      linear_combination (monom ![4, 2] + monom ![2, 4]) * hhalf
    rw [hid]
    exact IsSumSq.add
      (IsSumSq.add (IsSumSq.add (IsSumSq.add (isSumSq_sq _) (isSumSq_sq _)) (isSumSq_sq _))
        (isSumSq_sq _))
      (isSumSq_sq _)
  have h11_not_Vmax : ∀ V_max : Finset (Fin 2 → ℝ),
      IsMaxEvenMediatedSet motzkinBase V_max → natToReal ![1, 1] ∉ V_max := by
    intro V_max hVmax hmem
    rcases isEvenMediatedSet_iff.mp (isMaxEvenMediatedSet_iff.mp hVmax).1 with ⟨G, hG, hGV⟩
    have h11_eq : natToReal ![1, 1] = pt2 1 1 := by
      ext i; fin_cases i <;> simp
    exact (motzkin_not_mem_evenMediatedGraph hG).2 (h11_eq ▸ hGV ▸ hmem)
  exact ⟨hf1_nn, hf2_nn, hsum_sos, h11_not_ev, h11_not_Vmax⟩

end Papers.arxiv_2502_03288
