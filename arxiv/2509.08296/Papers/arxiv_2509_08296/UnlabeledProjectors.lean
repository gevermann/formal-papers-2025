module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08296.OccupationAndOperators

/-!
# Identical-Particle Review and Unlabeled Quantum Multigraph Projectors

Formalizes Section 3.0–3.1 (lines 503–645) of Kassahun H. Betre and Nathan Lewis, *Dynamical
Quantum Multigraphs* (`arXiv:2509.08296v1`), under standard Lean axioms: identical-particle
review, Bosonic count `C(N + D - 1, N)`, Pauli exclusion, Fermionic count `C(D, N)`, projectors
`symProjector`/`antisymProjector`, coset expansion, Fig. 4 benchmark, and Lemmas 3.1–3.3.

## Main declarations

* `ParticleQuantumSpace`, `particleKet`, `particlePermOp`, `particleOccCounts`,
  `particleSymmetrizer`, `particleAntisymmetrizer`, `card_weakCompositions_fin`.
* `symProjector`, `antisymProjector`, `antisymProjector_eq_symProjector`, `SymUnlabeledSubspace`,
  `AntisymUnlabeledSubspace`, `undirConfigOrbit`, `crossAntisymOfSym`, `crossSymOfAntisym`.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 3.0–3.1
  (`\label{sec:unlabeledQuantumGraphs}`, lines 503–645, Lemmas 3.1–3.3, Fig. 4).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

/-! ### 1. Identical-Particle Review, Weak Compositions, and Pauli Exclusion (lines 507–533) -/

/-- Distinguishable `N`-particle Hilbert space indexed by state assignments `Fin N → Fin D`. -/
abbrev ParticleQuantumSpace (N D : ℕ) := EuclideanSpace ℂ (Fin N → Fin D)

/-- Complex dimension of `ParticleQuantumSpace N D` is `D ^ N`. -/
theorem finrank_particleQuantumSpace (N D : ℕ) :
    Module.finrank ℂ (ParticleQuantumSpace N D) = D ^ N := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Computational basis ket `|m_1, ..., m_N⟩` in `ParticleQuantumSpace N D`. -/
noncomputable def particleKet {N D : ℕ} (m : Fin N → Fin D) : ParticleQuantumSpace N D :=
  EuclideanSpace.single m 1

/-- Explicit `EuclideanSpace.single` representation of `particleKet`. -/
theorem particleKet_def {N D : ℕ} (m : Fin N → Fin D) :
    particleKet m = EuclideanSpace.single m 1 := by rfl

@[simp] theorem particleKet_ofLp {N D : ℕ} (m x : Fin N → Fin D) :
    (particleKet m).ofLp x = if x = m then (1 : ℂ) else 0 := by classical simp [particleKet]

@[simp] theorem inner_particleKet {N D : ℕ} (m₁ m₂ : Fin N → Fin D) :
    inner ℂ (particleKet m₁) (particleKet m₂) = if m₁ = m₂ then (1 : ℂ) else 0 := by
  classical simp only [particleKet, EuclideanSpace.inner_single_left, PiLp.ofLp_single]
  by_cases h : m₁ = m₂ <;> simp [h]

/-- Permutation action `(π • m) i = m (π⁻¹ i)` on `N`-particle state configurations. -/
def permParticleConfig {N D : ℕ} (π : Equiv.Perm (Fin N)) (m : Fin N → Fin D) : Fin N → Fin D :=
  fun i ↦ m (π⁻¹ i)

@[simp] theorem permParticleConfig_apply {N D : ℕ} (π : Equiv.Perm (Fin N)) (m : Fin N → Fin D)
    (i : Fin N) : permParticleConfig π m i = m (π⁻¹ i) := by rfl

@[simp] theorem permParticleConfig_one {N D : ℕ} (m : Fin N → Fin D) :
    permParticleConfig (1 : Equiv.Perm (Fin N)) m = m := by ext i; simp

@[simp] theorem permParticleConfig_mul {N D : ℕ} (π₁ π₂ : Equiv.Perm (Fin N))
    (m : Fin N → Fin D) :
    permParticleConfig (π₁ * π₂) m = permParticleConfig π₁ (permParticleConfig π₂ m) := by
  ext i; simp [mul_inv_rev]

/-- Unitary permutation representation of `Equiv.Perm (Fin N)` on `ParticleQuantumSpace N D`. -/
noncomputable def particlePermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    Module.End ℂ (ParticleQuantumSpace N D) where
  toFun ψ := ∑ m : Fin N → Fin D, ψ.ofLp m • particleKet (permParticleConfig π m)
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

@[simp] theorem particlePermOp_particleKet {N D : ℕ} (π : Equiv.Perm (Fin N))
    (m : Fin N → Fin D) :
    particlePermOp π (particleKet m) = particleKet (permParticleConfig π m) := by
  classical simp only [particlePermOp, LinearMap.coe_mk, AddHom.coe_mk, particleKet_ofLp]
  rw [Finset.sum_eq_single m] <;> simp +contextual

private theorem particleQuantumSpace_ext_ket {N D : ℕ}
    (T₁ T₂ : Module.End ℂ (ParticleQuantumSpace N D))
    (hket : ∀ b : Fin N → Fin D, T₁ (particleKet b) = T₂ (particleKet b)) : T₁ = T₂ := by
  ext ψ m; classical
  have hψ : ψ = ∑ b : Fin N → Fin D, ψ.ofLp b • particleKet b := by ext x; simp
  have hlin : T₁ ψ = T₂ ψ := by rw [hψ]; simp [map_sum, map_smul, hket]
  exact congrArg (fun v : ParticleQuantumSpace N D ↦ v.ofLp m) hlin

@[simp] theorem particlePermOp_one {N D : ℕ} :
    particlePermOp (1 : Equiv.Perm (Fin N)) = (1 : Module.End ℂ (ParticleQuantumSpace N D)) :=
  particleQuantumSpace_ext_ket _ _ fun b ↦ by simp

/-- Multiplicativity of `particlePermOp`. -/
theorem particlePermOp_mul {N D : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) :
    (particlePermOp (π₁ * π₂) : Module.End ℂ (ParticleQuantumSpace N D)) =
      particlePermOp π₁ * particlePermOp π₂ :=
  particleQuantumSpace_ext_ket _ _ fun b ↦ by simp [mul_apply_eq_comp, permParticleConfig_mul]

/-- Unitarity of `particlePermOp π` on `ParticleQuantumSpace N D`. -/
theorem inner_particlePermOp {N D : ℕ} (π : Equiv.Perm (Fin N))
    (ψ₁ ψ₂ : ParticleQuantumSpace N D) :
    inner ℂ (particlePermOp π ψ₁) (particlePermOp π ψ₂) = inner ℂ ψ₁ ψ₂ := by
  classical
  have hket (ψ : ParticleQuantumSpace N D) : ψ = ∑ b, ψ.ofLp b • particleKet b := by ext x; simp
  have hinj : Function.Injective (permParticleConfig π : (Fin N → Fin D) → _) := fun _ _ h ↦ by
    simpa [← permParticleConfig_mul] using congrArg (permParticleConfig π⁻¹) h
  rw [hket ψ₁, hket ψ₂]
  simp only [map_sum, map_smul, particlePermOp_particleKet, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, inner_particleKet, hinj.eq_iff]

/-- Equivalence between `Fin N → Fin D` and `WeakOrderedPartition (Fin N) D`. -/
noncomputable def particleConfigEquivWeakPartition (N D : ℕ) :
    (Fin N → Fin D) ≃ WeakOrderedPartition (Fin N) D :=
  configEquivWeakPartition (Fin N) D

/-- Under a particle permutation `π`, each occupation set `S_k` maps to `π(S_k)`. -/
theorem occupationSets_permParticleConfig_part {N D : ℕ} (π : Equiv.Perm (Fin N))
    (m : Fin N → Fin D) (k : Fin D) :
    (occupationSets (permParticleConfig π m)).part k = ((occupationSets m).part k).image π := by
  ext i; simp only [mem_occupationSets_part, permParticleConfig_apply, Finset.mem_image]
  exact ⟨fun h ↦ ⟨π⁻¹ i, h, by simp⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩

/-- Occupation-number tuple `(n_0, ..., n_{D-1})` counting particles in each state `|k⟩`. -/
def particleOccCounts {N D : ℕ} (m : Fin N → Fin D) : Fin D → ℕ :=
  fun k ↦ ((occupationSets m).part k).card

@[simp] theorem particleOccCounts_apply {N D : ℕ} (m : Fin N → Fin D) (k : Fin D) :
    particleOccCounts m k = ((occupationSets m).part k).card := by rfl

/-- The occupation numbers sum to the total particle number `N`. -/
theorem sum_particleOccCounts {N D : ℕ} (m : Fin N → Fin D) :
    ∑ k : Fin D, particleOccCounts m k = N := by
  have hp (k : Fin D) : (occupationSets m).part k = Finset.univ.filter (fun i ↦ m i = k) := by
    ext i; simp
  simp only [particleOccCounts_apply, hp]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := m) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Two `N`-particle configurations lie in the same `S_N`-orbit iff their `particleOccCounts`
coincide. -/
theorem exists_permParticleConfig_eq_iff {N D : ℕ} (m₁ m₂ : Fin N → Fin D) :
    (∃ π : Equiv.Perm (Fin N), permParticleConfig π m₁ = m₂) ↔
      particleOccCounts m₁ = particleOccCounts m₂ := by
  refine ⟨by rintro ⟨π, rfl⟩; ext k; simp [occupationSets_permParticleConfig_part,
    Finset.card_image_of_injective _ π.injective], fun hcounts ↦ ?_⟩
  have hp (m : Fin N → Fin D) (k : Fin D) :
      (occupationSets m).part k = Finset.univ.filter (fun i ↦ m i = k) := by ext i; simp
  have hcard (k : Fin D) :
      Fintype.card {i : Fin N // m₁ i = k} = Fintype.card {i : Fin N // m₂ i = k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← hp m₁ k, ← hp m₂ k]
    exact congrFun hcounts k
  let e := fun k : Fin D ↦ Fintype.equivOfCardEq (hcard k)
  let π : Equiv.Perm (Fin N) :=
    (Equiv.sigmaFiberEquiv m₁).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv m₂))
  refine ⟨π, funext fun j ↦ ?_⟩
  have hsymm : π⁻¹ j = ((e (m₂ j)).symm ⟨j, rfl⟩).1 := rfl
  rw [permParticleConfig_apply, hsymm]; exact ((e (m₂ j)).symm ⟨j, rfl⟩).2

private theorem finite_weakCompositions_fin (N D : ℕ) :
    Finite {n : Fin D → ℕ // ∑ k : Fin D, n k = N} := by
  refine Finite.of_injective
    (fun x : {n : Fin D → ℕ // ∑ k : Fin D, n k = N} ↦ fun k : Fin D ↦
      (⟨x.1 k, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans_eq x.2)⟩ :
        Fin (N + 1))) fun _ _ h ↦ ?_
  ext k; exact congrArg Fin.val (congrFun h k)

private theorem sum_range_choose_hockey (d N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (d + m).choose d = (d + N + 1).choose (d + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_comm (Nat.choose _ _), ← add_assoc d N 1]
    simpa [add_assoc] using (Nat.choose_succ_succ' (d + N + 1) d).symm

private theorem card_weakCompositions_succ (N d : ℕ) :
    Nat.card {n : Fin (d + 1) → ℕ // ∑ k : Fin (d + 1), n k = N} = (N + d).choose N := by
  induction d generalizing N with
  | zero =>
    let heq : {n : Fin 1 → ℕ // ∑ k : Fin 1, n k = N} ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨fun _ ↦ N, by simp⟩
        left_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (funext fun k ↦ by fin_cases k; simpa using hn.symm)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_unique, add_zero, Nat.choose_self]
  | succ d ih =>
    let splitEquiv : {n : Fin (d + 2) → ℕ // ∑ k : Fin (d + 2), n k = N} ≃
        Σ j : Fin (N + 1), {m : Fin (d + 1) → ℕ // ∑ k : Fin (d + 1), m k = N - j.1} :=
      { toFun := fun ⟨n, hn⟩ ↦
          ⟨⟨n 0, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ 0)).trans_eq hn)⟩,
            ⟨Fin.tail n, by rw [Fin.sum_univ_succ] at hn; dsimp [Fin.tail]; omega⟩⟩
        invFun := fun ⟨j, ⟨m, hm⟩⟩ ↦ ⟨Fin.cons j.1 m, by
          rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
          have := Nat.le_of_lt_succ j.2; omega⟩
        left_inv := fun ⟨n, _⟩ ↦ Subtype.ext (Fin.cons_self_tail n)
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by ext <;> simp [Fin.tail] }
    have := fun j : Fin (N + 1) ↦ finite_weakCompositions_fin (N - j.1) (d + 1)
    rw [Nat.card_congr splitEquiv, Nat.card_sigma]
    simp only [ih, Fin.sum_univ_eq_sum_range (fun j ↦ (N - j + d).choose (N - j)) (N + 1)]
    have hrefl := Finset.sum_range_reflect (fun m ↦ (m + d).choose m) (N + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hsymm : ∑ m ∈ Finset.range (N + 1), (m + d).choose m =
        ∑ m ∈ Finset.range (N + 1), (d + m).choose d :=
      Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m d, Nat.choose_symm_add]
    rw [hrefl, hsymm, sum_range_choose_hockey, add_comm d N, add_assoc, Nat.choose_symm_add]

/-- For `1 ≤ D`, Bosonic weak compositions of `N` into `D` parts count `(N + D - 1).choose N`. -/
theorem card_weakCompositions_fin (N : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    Nat.card {n : Fin D → ℕ // ∑ k : Fin D, n k = N} = (N + D - 1).choose N := by
  cases D with | zero => omega | succ d => simpa using card_weakCompositions_succ N d

/-- Normalized many-body symmetrizer `(1 / √(N!)) ∑_{π ∈ S_N} π` on `ParticleQuantumSpace N D`. -/
noncomputable def particleSymmetrizer {N D : ℕ} : Module.End ℂ (ParticleQuantumSpace N D) :=
  (((N.factorial : ℝ).sqrt : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin N), particlePermOp π

/-- Normalized many-body antisymmetrizer `(1 / √(N!)) ∑_{π ∈ S_N} sgn(π) π`. -/
noncomputable def particleAntisymmetrizer {N D : ℕ} : Module.End ℂ (ParticleQuantumSpace N D) :=
  (((N.factorial : ℝ).sqrt : ℂ))⁻¹ •
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) • particlePermOp π

/-- Pauli exclusion: `particleAntisymmetrizer` annihilates `|m⟩` when `i ≠ j` and `m i = m j`. -/
theorem particleAntisymmetrizer_particleKet_eq_zero_of_eq {N D : ℕ} {m : Fin N → Fin D}
    {i j : Fin N} (hij : i ≠ j) (hm : m i = m j) :
    particleAntisymmetrizer (particleKet m) = 0 := by
  let τ : Equiv.Perm (Fin N) := Equiv.swap i j
  have hfix : permParticleConfig τ m = m := by
    ext x; simp only [permParticleConfig_apply, τ, Equiv.swap_inv]
    rcases eq_or_ne x i with rfl | hxi; · simp [hm.symm]
    rcases eq_or_ne x j with rfl | hxj; · simp [hm]
    simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  set S : ParticleQuantumSpace N D :=
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) • particlePermOp π (particleKet m)
  have hS_neg : S = -S :=
    (Equiv.sum_comp (Equiv.mulRight τ)
      (fun π ↦ ((Equiv.Perm.sign π : ℤ) : ℂ) • particlePermOp π (particleKet m))).symm.trans <| by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun π _ ↦ ?_
      change ((Equiv.Perm.sign (π * τ) : ℤ) : ℂ) • particlePermOp (π * τ) (particleKet m) = _
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, particlePermOp_mul,
        mul_apply_eq_comp, particlePermOp_particleKet, hfix]; simp
  have h2 : (2 : ℂ) • S = 0 := by rw [two_smul]; nth_rw 2 [hS_neg]; exact add_neg_cancel S
  rw [particleAntisymmetrizer, LinearMap.smul_apply, LinearMap.sum_apply]
  change (((N.factorial : ℝ).sqrt : ℂ))⁻¹ • S = 0
  rw [(smul_eq_zero.mp h2).resolve_left (by norm_num), smul_zero]

/-- Occupation-set Pauli exclusion: `1 < |S_k|` implies `particleAntisymmetrizer |m⟩ = 0`. -/
theorem particleAntisymmetrizer_particleKet_eq_zero_of_one_lt_card {N D : ℕ}
    {m : Fin N → Fin D} {k : Fin D} (hk : 1 < ((occupationSets m).part k).card) :
    particleAntisymmetrizer (particleKet m) = 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hk
  rw [mem_occupationSets_part] at hi hj
  exact particleAntisymmetrizer_particleKet_eq_zero_of_eq hij (hi.trans hj.symm)

/-- When `m` is injective, `particleAntisymmetrizer (particleKet m)` has unit norm. -/
theorem inner_particleAntisymmetrizer_particleKet_of_injective {N D : ℕ} {m : Fin N → Fin D}
    (hm : Function.Injective m) :
    inner ℂ (particleAntisymmetrizer (particleKet m))
      (particleAntisymmetrizer (particleKet m)) = 1 := by
  have horb_inj : Function.Injective (fun π : Equiv.Perm (Fin N) ↦ permParticleConfig π m) := by
    intro π₁ π₂ h; ext i; have hi : m (π₁⁻¹ (π₁ i)) = m (π₂⁻¹ (π₁ i)) := congrFun h (π₁ i)
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hi
    have hi2 := congrArg π₂ (hm hi); simp only [Equiv.apply_symm_apply] at hi2
    exact congrArg Fin.val hi2.symm
  simp only [particleAntisymmetrizer, LinearMap.smul_apply, LinearMap.sum_apply,
    particlePermOp_particleKet, inner_smul_left, inner_smul_right, inner_sum, sum_inner,
    inner_particleKet, horb_inj.eq_iff, map_inv₀, Complex.conj_ofReal]
  have hterm (x : Equiv.Perm (Fin N)) : ((Equiv.Perm.sign x : ℤ) : ℂ) *
      ((((N.factorial : ℝ).sqrt : ℂ))⁻¹ * ∑ y : Equiv.Perm (Fin N),
        (starRingEnd ℂ) ((Equiv.Perm.sign y : ℤ) : ℂ) * if y = x then (1 : ℂ) else 0) =
      (((N.factorial : ℝ).sqrt : ℂ))⁻¹ := by
    rw [Finset.sum_eq_single x]
    · rcases Int.units_eq_one_or (Equiv.Perm.sign x) with h | h <;> simp [h]
    · intro y _ hy; rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim, mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
  simp_rw [hterm]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hsq : (((N.factorial : ℝ).sqrt : ℂ)) * (((N.factorial : ℝ).sqrt : ℂ)) =
      (N.factorial : ℂ) := by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N.factorial)
  rw [← mul_assoc, mul_comm _ (N.factorial : ℂ), mul_assoc, ← mul_inv, hsq]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))

/-- When `D < N`, Pauli exclusion annihilates every basis ket in `ParticleQuantumSpace N D`. -/
theorem particleAntisymmetrizer_particleKet_eq_zero_of_lt {N D : ℕ} (hDN : D < N)
    (m : Fin N → Fin D) : particleAntisymmetrizer (particleKet m) = 0 := by
  obtain ⟨i, j, hij, hm⟩ := Fintype.exists_ne_map_eq_of_card_lt m (by simp [hDN])
  exact particleAntisymmetrizer_particleKet_eq_zero_of_eq hij hm

/-- For `N ≤ D`, Fermionic `N`-subsets of `Fin D` are nonempty of cardinality `D.choose N`. -/
theorem card_fermionicStateSubsets {N D : ℕ} (hND : N ≤ D) :
    ((Finset.univ : Finset (Fin D)).powersetCard N).card = D.choose N ∧
    0 < ((Finset.univ : Finset (Fin D)).powersetCard N).card := by
  have hcard : ((Finset.univ : Finset (Fin D)).powersetCard N).card = D.choose N := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact ⟨hcard, hcard ▸ Nat.choose_pos hND⟩

/-- `D = 3, N = 2` Fermionic benchmark: `3` state pairs give orthonormal antisymmetric kets. -/
theorem fermionic_three_states_benchmark :
    ((Finset.univ : Finset (Fin 3)).powersetCard 2).card = 3 ∧
    inner ℂ (particleAntisymmetrizer (particleKet (![1, 2] : Fin 2 → Fin 3)))
      (particleAntisymmetrizer (particleKet (![1, 2] : Fin 2 → Fin 3))) = 1 ∧
    inner ℂ (particleAntisymmetrizer (particleKet (![0, 2] : Fin 2 → Fin 3)))
      (particleAntisymmetrizer (particleKet (![0, 2] : Fin 2 → Fin 3))) = 1 ∧
    inner ℂ (particleAntisymmetrizer (particleKet (![0, 1] : Fin 2 → Fin 3)))
      (particleAntisymmetrizer (particleKet (![0, 1] : Fin 2 → Fin 3))) = 1 ∧
    inner ℂ (particleAntisymmetrizer (particleKet (![1, 2] : Fin 2 → Fin 3)))
      (particleAntisymmetrizer (particleKet (![0, 2] : Fin 2 → Fin 3))) = 0 ∧
    inner ℂ (particleAntisymmetrizer (particleKet (![1, 2] : Fin 2 → Fin 3)))
      (particleAntisymmetrizer (particleKet (![0, 1] : Fin 2 → Fin 3))) = 0 ∧
    inner ℂ (particleAntisymmetrizer (particleKet (![0, 2] : Fin 2 → Fin 3)))
      (particleAntisymmetrizer (particleKet (![0, 1] : Fin 2 → Fin 3))) = 0 := by
  have h12_02 : ∀ π σ : Equiv.Perm (Fin 2),
      permParticleConfig π (![1, 2] : Fin 2 → Fin 3) ≠ permParticleConfig σ ![0, 2] := by decide
  have h12_01 : ∀ π σ : Equiv.Perm (Fin 2),
      permParticleConfig π (![1, 2] : Fin 2 → Fin 3) ≠ permParticleConfig σ ![0, 1] := by decide
  have h02_01 : ∀ π σ : Equiv.Perm (Fin 2),
      permParticleConfig π (![0, 2] : Fin 2 → Fin 3) ≠ permParticleConfig σ ![0, 1] := by decide
  refine ⟨by decide, inner_particleAntisymmetrizer_particleKet_of_injective (by decide),
    inner_particleAntisymmetrizer_particleKet_of_injective (by decide),
    inner_particleAntisymmetrizer_particleKet_of_injective (by decide), ?_, ?_, ?_⟩ <;>
  simp [particleAntisymmetrizer, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner, inner_particleKet, h12_02, h12_01, h02_01]

/-! ### 2. Unlabeled Quantum Multigraph Projectors and Coset Expansion (lines 535–585) -/

private theorem perm_orbit_sum_and_card {N : ℕ} {X : Type*} [DecidableEq X] {M : Type*}
    [AddCommMonoid M] (act : Equiv.Perm (Fin N) → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ π₁ π₂ x, act (π₁ * π₂) x = act π₁ (act π₂ x)) (x₀ : X) (F : X → M) :
    let orb := Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ act π x₀)
    let stab := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ act σ x₀ = x₀)
    orb.card * stab.card = N.factorial ∧
    ∑ π : Equiv.Perm (Fin N), F (act π x₀) = stab.card • ∑ y ∈ orb, F y := by
  dsimp only
  set orb := Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ act π x₀)
  set stab := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ act σ x₀ = x₀)
  have hfib : ∀ y ∈ orb,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ act π x₀ = y)).card = stab.card := by
    intro y hy; obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun π _ ↦ τ⁻¹ * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hπ ⊢
      rw [hmul, hπ, ← hmul, inv_mul_cancel, hone]
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hσ
      exact ⟨τ * σ, by simp [hmul, hσ], by simp⟩
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) ↦ act π x₀)
    (s := Finset.univ) (t := orb) (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  refine ⟨by rw [h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul], ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin N) ↦ act π x₀)
    (s := Finset.univ) (t := orb) (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
    Finset.sum_const, hfib y hy]

private def singleEdgeGraph {N : ℕ} (s : Sym2 (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ s(u, v) = s
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Underlying `Sym2` action of `permUndirEdge`: `(π • e).1 = Sym2.map π e.1`. -/
theorem permUndirEdge_val {N : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    (permUndirEdge π e).1 = Sym2.map π e.1 := by
  have hadj : permSimpleGraph π (singleEdgeGraph e.1) = singleEdgeGraph (Sym2.map π e.1) := by
    ext u v; simp only [permSimpleGraph_adj, singleEdgeGraph]
    exact ⟨fun ⟨hne, hs⟩ ↦ ⟨fun h ↦ hne (by simp [h]), by rw [← hs]; simp⟩,
      fun ⟨hne, hs⟩ ↦ ⟨fun h ↦ hne (by simpa using h),
        by simpa [Sym2.map_map] using congrArg (Sym2.map (π⁻¹ : Equiv.Perm (Fin N))) hs⟩⟩
  have heval := congrFun (simpleGraphEquivConfig_perm π (singleEdgeGraph e.1)) (permUndirEdge π e)
  rw [permUndirConfig_apply, permUndirEdge_inv_mul] at heval
  have he0 : simpleGraphEquivConfig N (singleEdgeGraph e.1) e = 0 := by
    rw [simpleGraphEquivConfig_apply_eq_zero_iff]; rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs; exact ⟨hs, rfl⟩
  rw [he0, hadj] at heval
  have hmem := (simpleGraphEquivConfig_apply_eq_zero_iff
    (singleEdgeGraph (Sym2.map π e.1)) (permUndirEdge π e)).mp heval
  rcases h : permUndirEdge π e with ⟨s', _⟩
  rw [h] at hmem; induction s' using Sym2.ind with | _ _ _ => exact hmem.2

private def mapUndirEdge {N : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) : UndirEdge N :=
  ⟨Sym2.map π e.1, by rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs ⊢; exact π.injective.ne hs⟩

private theorem permUndirEdge_eq_mapUndirEdge {N : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    permUndirEdge π e = mapUndirEdge π e := Subtype.ext (permUndirEdge_val π e)

private theorem undirKet_inj {N D : ℕ} {c₁ c₂ : UndirMultigraphConfig N D}
    (h : undirKet c₁ = undirKet c₂) : c₁ = c₂ := by
  classical simpa [undirKet_ofLp] using congrArg (fun v : UndirQuantumSpace N D ↦ v.ofLp c₁) h

/-- Idempotent symmetrization projector `𝒮 = (1 / N!) ∑_{π ∈ S_N} π`. -/
noncomputable def symProjector {N D : ℕ} : Module.End ℂ (UndirQuantumSpace N D) :=
  ((N.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin N), symPermOp π

/-- Explicit sum formula for `symProjector`. -/
theorem symProjector_def {N D : ℕ} : (symProjector : Module.End ℂ (UndirQuantumSpace N D)) =
    ((N.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin N), symPermOp π := by rfl

/-- Idempotent antisymmetrization projector `𝒜 = (1 / N!) ∑_{π ∈ S_N} sgn(π) π_A`. -/
noncomputable def antisymProjector {N D : ℕ} : Module.End ℂ (UndirQuantumSpace N D) :=
  ((N.factorial : ℂ))⁻¹ •
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) • antisymPermOp π

/-- Explicit sum formula for `antisymProjector`. -/
theorem antisymProjector_def {N D : ℕ} :
    (antisymProjector : Module.End ℂ (UndirQuantumSpace N D)) = ((N.factorial : ℂ))⁻¹ •
      ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) • antisymPermOp π := by rfl

/-- `antisymProjector` coincides with `symProjector` since `sgn(π)^2 = 1`. -/
theorem antisymProjector_eq_symProjector {N D : ℕ} :
    (antisymProjector : Module.End ℂ (UndirQuantumSpace N D)) = symProjector := by
  simp only [antisymProjector, symProjector]; congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [antisymPermOp_eq_smul_symPermOp, smul_smul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- Physical subspace of symmetric unlabeled quantum multigraphs `range(𝒮)`. -/
noncomputable def SymUnlabeledSubspace (N D : ℕ) : Submodule ℂ (UndirQuantumSpace N D) :=
  LinearMap.range (symProjector (N := N) (D := D))

/-- Physical subspace of antisymmetric unlabeled quantum multigraphs `range(𝒜)`. -/
noncomputable def AntisymUnlabeledSubspace (N D : ℕ) : Submodule ℂ (UndirQuantumSpace N D) :=
  LinearMap.range (antisymProjector (N := N) (D := D))

/-- Classical `Equiv.Perm (Fin N)` orbit `{π • c | π ∈ S_N}` of a multigraph configuration `c`. -/
noncomputable def undirConfigOrbit {N D : ℕ} (c : UndirMultigraphConfig N D) :
    Finset (UndirMultigraphConfig N D) := by
  classical exact Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ permUndirConfig π c)

@[simp] theorem mem_undirConfigOrbit {N D : ℕ} (c d : UndirMultigraphConfig N D) :
    d ∈ undirConfigOrbit c ↔ ∃ π : Equiv.Perm (Fin N), permUndirConfig π c = d := by
  classical simp [undirConfigOrbit]

/-- A vertex permutation fixes `|c⟩` under `symPermOp` iff it fixes `c`. -/
theorem mem_symQuantumAut_undirKet_iff {N D : ℕ} (c : UndirMultigraphConfig N D)
    (π : Equiv.Perm (Fin N)) :
    π ∈ symQuantumAut (undirKet c) ↔ permUndirConfig π c = c := by
  rw [mem_symQuantumAut, symPermOp_undirKet]; exact ⟨undirKet_inj, fun h ↦ by rw [h]⟩

private theorem card_stab_undirConfig {N D : ℕ} (c : UndirMultigraphConfig N D) :
    (by classical exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦
      permUndirConfig σ c = c)).card) = Nat.card (symQuantumAut (undirKet c)) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (mem_symQuantumAut_undirKet_iff c σ).mpr hσ⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (mem_symQuantumAut_undirKet_iff c σ).mp hσ⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Orbit-stabilizer cardinality identity `|orb(c)| * |Γ(|c⟩)| = N!`. -/
theorem card_undirConfigOrbit_mul_aut {N D : ℕ} (c : UndirMultigraphConfig N D) :
    (undirConfigOrbit c).card * Nat.card (symQuantumAut (undirKet c)) = N.factorial := by
  classical
  have h := (perm_orbit_sum_and_card permUndirConfig permUndirConfig_one permUndirConfig_mul c
    (fun _ ↦ (0 : ℕ))).1
  rwa [card_stab_undirConfig] at h

/-- Coset/orbit expansion of `symProjector` on a computational basis ket `|c⟩`. -/
theorem symProjector_undirKet {N D : ℕ} (c : UndirMultigraphConfig N D) :
    symProjector (undirKet c) = ((Nat.card (symQuantumAut (undirKet c)) : ℂ) /
      (N.factorial : ℂ)) • ∑ d ∈ undirConfigOrbit c, undirKet d := by
  classical
  simp only [symProjector, LinearMap.smul_apply, LinearMap.sum_apply, symPermOp_undirKet]
  have h := (perm_orbit_sum_and_card permUndirConfig permUndirConfig_one permUndirConfig_mul c
    undirKet).2
  rw [h, card_stab_undirConfig, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_eq_div]; rfl

/-- Coset/orbit expansion of `antisymProjector` on a computational basis ket `|c⟩`. -/
theorem antisymProjector_undirKet {N D : ℕ} (c : UndirMultigraphConfig N D) :
    antisymProjector (undirKet c) = ((Nat.card (antisymQuantumAut (undirKet c)) : ℂ) /
      (N.factorial : ℂ)) • ∑ d ∈ undirConfigOrbit c, undirKet d := by
  rw [antisymProjector_eq_symProjector, antisymQuantumAut_undirKet_eq_sym, symProjector_undirKet]

/-- Configuration `|{01, 03, 12, 23}, ∅, {02, 13}⟩` on `N = 4, D = 3` (Fig. 4 `4`-cycle). -/
def fig4CycleConfig : UndirMultigraphConfig 4 3 :=
  fun e ↦ if e.1 = s(0, 2) ∨ e.1 = s(1, 3) then 2 else 0

/-- Dihedral `D_4` 4-cycle benchmark on `N = 4, D = 3` (`|Γ| = 8` and `3`-term coset sum). -/
theorem fig4_dihedral_cycle_benchmark :
    Nat.card (antisymQuantumAut (undirKet fig4CycleConfig)) = 8 ∧
    antisymProjector (undirKet fig4CycleConfig) = (1 / 3 : ℂ) •
      (undirKet fig4CycleConfig - antisymPermOp (Equiv.swap 0 1) (undirKet fig4CycleConfig) -
        antisymPermOp (Equiv.swap 0 3) (undirKet fig4CycleConfig)) ∧
    antisymProjector (undirKet fig4CycleConfig) = (1 / 3 : ℂ) •
      (undirKet fig4CycleConfig + undirKet (permUndirConfig (Equiv.swap 0 1) fig4CycleConfig) +
        undirKet (permUndirConfig (Equiv.swap 0 3) fig4CycleConfig)) := by
  classical
  let m (π : Equiv.Perm (Fin 4)) : UndirMultigraphConfig 4 3 :=
    fun e ↦ fig4CycleConfig (mapUndirEdge π⁻¹ e)
  have hne_dec : fig4CycleConfig ≠ m (Equiv.swap 0 1) ∧ fig4CycleConfig ≠ m (Equiv.swap 0 3) ∧
      m (Equiv.swap 0 1) ≠ m (Equiv.swap 0 3) := by decide
  have horb_dec : ∀ π : Equiv.Perm (Fin 4),
      m π = fig4CycleConfig ∨ m π = m (Equiv.swap 0 1) ∨ m π = m (Equiv.swap 0 3) := by decide
  have haut_dec : (Finset.univ.filter (fun π ↦ m π = fig4CycleConfig)).card = 8 := by decide
  have hmap (π : Equiv.Perm (Fin 4)) : permUndirConfig π fig4CycleConfig = m π := by
    ext e; rw [permUndirConfig_apply, permUndirEdge_eq_mapUndirEdge]
  have haut : Nat.card (antisymQuantumAut (undirKet fig4CycleConfig)) = 8 := by
    rw [antisymQuantumAut_undirKet_eq_sym, ← card_stab_undirConfig]
    simp_rw [hmap]; exact haut_dec
  let c₁ := permUndirConfig (Equiv.swap 0 1) fig4CycleConfig
  let c₂ := permUndirConfig (Equiv.swap 0 3) fig4CycleConfig
  have horb : undirConfigOrbit fig4CycleConfig = {fig4CycleConfig, c₁, c₂} := by
    ext d; rw [mem_undirConfigOrbit]
    simp only [Finset.mem_insert, Finset.mem_singleton, c₁, c₂, hmap]
    refine ⟨by rintro ⟨π, rfl⟩; exact horb_dec π, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨Equiv.swap 0 1, rfl⟩
    · exact ⟨Equiv.swap 0 3, rfl⟩
  have hne : fig4CycleConfig ≠ c₁ ∧ fig4CycleConfig ≠ c₂ ∧ c₁ ≠ c₂ := by
    simpa only [c₁, c₂, hmap] using hne_dec
  have hproj : antisymProjector (undirKet fig4CycleConfig) =
      (1 / 3 : ℂ) • (undirKet fig4CycleConfig + undirKet c₁ + undirKet c₂) := by
    rw [antisymProjector_undirKet, haut, horb, Finset.sum_insert (by simp [hne.1, hne.2.1]),
      Finset.sum_insert (by simp [hne.2.2]), Finset.sum_singleton, add_assoc]; norm_num
  refine ⟨haut, ?_, hproj⟩
  rw [hproj, antisymPermOp_undirKet, antisymPermOp_undirKet,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3)]
  simp [c₁, c₂, sub_neg_eq_add]

/-! ### 3. Properties of the (Anti)symmetrizer — Lemmas 3.1, 3.2, 3.3 (lines 586–645) -/

/-- Left `S_N`-invariance of `symProjector`: `π 𝒮 = 𝒮`. -/
theorem symPermOp_mul_symProjector {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    (symPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * symProjector = symProjector := by
  simp only [symProjector, Algebra.mul_smul_comm, Finset.mul_sum, ← symPermOp_mul]
  congr 1; exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ ↦ symPermOp σ)

/-- Right `S_N`-invariance of `symProjector`: `𝒮 π = 𝒮`. -/
theorem symProjector_mul_symPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    (symProjector : Module.End ℂ (UndirQuantumSpace N D)) * symPermOp π = symProjector := by
  simp only [symProjector, Algebra.smul_mul_assoc, Finset.sum_mul, ← symPermOp_mul]
  congr 1; exact Equiv.sum_comp (Equiv.mulRight π) (fun σ ↦ symPermOp σ)

/-- Left `S_N`-sign covariance of `antisymProjector`: `π_A 𝒜 = sgn(π) 𝒜`. -/
theorem antisymPermOp_mul_antisymProjector {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * antisymProjector =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • antisymProjector := by
  rw [antisymProjector_eq_symProjector, antisymPermOp_eq_smul_symPermOp, Algebra.smul_mul_assoc,
    symPermOp_mul_symProjector]

/-- Right `S_N`-sign covariance of `antisymProjector`: `𝒜 π_A = sgn(π) 𝒜`. -/
theorem antisymProjector_mul_antisymPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    (antisymProjector : Module.End ℂ (UndirQuantumSpace N D)) * antisymPermOp π =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • antisymProjector := by
  rw [antisymProjector_eq_symProjector, antisymPermOp_eq_smul_symPermOp, Algebra.mul_smul_comm,
    symProjector_mul_symPermOp]

/-- Antisymmetrization operator `(1 / N!) ∑_{π ∈ S_N} sgn(π) π_S` applied to `ℋ^S_MG`. -/
noncomputable def crossAntisymOfSym {N D : ℕ} : Module.End ℂ (UndirQuantumSpace N D) :=
  ((N.factorial : ℂ))⁻¹ •
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) • symPermOp π

/-- Explicit sum formula for `crossAntisymOfSym`. -/
theorem crossAntisymOfSym_def {N D : ℕ} :
    (crossAntisymOfSym : Module.End ℂ (UndirQuantumSpace N D)) = ((N.factorial : ℂ))⁻¹ •
      ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) • symPermOp π := by rfl

/-- Symmetrization operator `(1 / N!) ∑_{π ∈ S_N} π_A` applied to `ℋ^A_MG`. -/
noncomputable def crossSymOfAntisym {N D : ℕ} : Module.End ℂ (UndirQuantumSpace N D) :=
  ((N.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin N), antisymPermOp π

/-- Explicit sum formula for `crossSymOfAntisym`. -/
theorem crossSymOfAntisym_def {N D : ℕ} : (crossSymOfAntisym :
    Module.End ℂ (UndirQuantumSpace N D)) = ((N.factorial : ℂ))⁻¹ •
      ∑ π : Equiv.Perm (Fin N), antisymPermOp π := by rfl

/-- `crossSymOfAntisym` and `crossAntisymOfSym` coincide on `UndirQuantumSpace N D`. -/
theorem crossSymOfAntisym_eq_crossAntisymOfSym {N D : ℕ} :
    (crossSymOfAntisym : Module.End ℂ (UndirQuantumSpace N D)) = crossAntisymOfSym := by
  simp only [crossSymOfAntisym, crossAntisymOfSym, antisymPermOp_eq_smul_symPermOp]

/-- For `2 ≤ N`, the sum of permutation signs over `Equiv.Perm (Fin N)` vanishes. -/
theorem sum_perm_sign_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) = 0 := by
  let τ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hZ : ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℤ) = 0 := by
    set S : ℤ := ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℤ)
    have hneg : S = -S :=
      (Equiv.sum_comp (Equiv.mulLeft τ) (fun π ↦ (Equiv.Perm.sign π : ℤ))).symm.trans <| by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun π _ ↦ by
          simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    omega
  exact_mod_cast hZ

/-- For `2 ≤ N`, antisymmetrizing any projected symmetric state vanishes: `𝒜_S 𝒮 = 0`. -/
theorem crossAntisymOfSym_mul_symProjector {N D : ℕ} (hN : 2 ≤ N) :
    (crossAntisymOfSym : Module.End ℂ (UndirQuantumSpace N D)) * symProjector = 0 := by
  simp only [crossAntisymOfSym, Algebra.smul_mul_assoc, Finset.sum_mul,
    symPermOp_mul_symProjector, ← Finset.sum_smul, sum_perm_sign_eq_zero hN, zero_smul, smul_zero]

/-- For `2 ≤ N`, symmetrizing any projected antisymmetric state vanishes: `𝒮_A 𝒜 = 0`. -/
theorem crossSymOfAntisym_mul_antisymProjector {N D : ℕ} (hN : 2 ≤ N) :
    (crossSymOfAntisym : Module.End ℂ (UndirQuantumSpace N D)) * antisymProjector = 0 := by
  rw [crossSymOfAntisym_eq_crossAntisymOfSym, antisymProjector_eq_symProjector,
    crossAntisymOfSym_mul_symProjector hN]

/-- `crossAntisymOfSym` annihilates `SymUnlabeledSubspace N D` for `2 ≤ N`. -/
theorem crossAntisymOfSym_apply_eq_zero {N D : ℕ} (hN : 2 ≤ N) {ψ : UndirQuantumSpace N D}
    (hψ : ψ ∈ SymUnlabeledSubspace N D) : crossAntisymOfSym ψ = 0 := by
  rcases hψ with ⟨x, rfl⟩; exact LinearMap.congr_fun (crossAntisymOfSym_mul_symProjector hN) x

/-- `crossSymOfAntisym` annihilates `AntisymUnlabeledSubspace N D` for `2 ≤ N`. -/
theorem crossSymOfAntisym_apply_eq_zero {N D : ℕ} (hN : 2 ≤ N) {ψ : UndirQuantumSpace N D}
    (hψ : ψ ∈ AntisymUnlabeledSubspace N D) : crossSymOfAntisym ψ = 0 := by
  rcases hψ with ⟨x, rfl⟩; exact LinearMap.congr_fun (crossSymOfAntisym_mul_antisymProjector hN) x

/-- Configuration `|0⟩_{01} |1⟩_{02} |2⟩_{12}` on `N = 3, D = 3` (`|Γ| = 1`, Fig. 3 Right). -/
def fig3RightConfig : UndirMultigraphConfig 3 3 :=
  fun e ↦ if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else 2

/-- Genuine-carrier counterexample on unprojected `fig3RightConfig` (`N = 3, D = 3`). -/
theorem crossAntisymOfSym_fig3Right_ne_zero :
    crossAntisymOfSym (undirKet fig3RightConfig) ≠ 0 ∧
    crossSymOfAntisym (undirKet fig3RightConfig) ≠ 0 := by
  have htriv_dec : ∀ π : Equiv.Perm (Fin 3),
      (fun e ↦ fig3RightConfig (mapUndirEdge π⁻¹ e)) = fig3RightConfig ↔ π = 1 := by decide
  have htriv (π : Equiv.Perm (Fin 3)) :
      permUndirConfig π fig3RightConfig = fig3RightConfig ↔ π = 1 := by
    have hm : permUndirConfig π fig3RightConfig =
        fun e ↦ fig3RightConfig (mapUndirEdge π⁻¹ e) := by
      ext e; rw [permUndirConfig_apply, permUndirEdge_eq_mapUndirEdge]
    rw [hm]; exact htriv_dec π
  have hne : crossAntisymOfSym (undirKet fig3RightConfig) ≠ 0 := fun h0 ↦ by
    have heval := congrArg (fun v : UndirQuantumSpace 3 3 ↦ v.ofLp fig3RightConfig) h0; classical
    simp only [crossAntisymOfSym, LinearMap.smul_apply, LinearMap.sum_apply, symPermOp_undirKet,
      PiLp.smul_apply, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, undirKet_ofLp,
      smul_eq_mul] at heval
    have hsum : (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℂ) *
        if fig3RightConfig = permUndirConfig π fig3RightConfig then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro π _ hπ; rw [ite_eq_right_iff.mpr fun h ↦ (hπ ((htriv π).mp h.symm)).elim, mul_zero]
      · intro h; exact (h (Finset.mem_univ 1)).elim
    rw [hsum] at heval; norm_num [Nat.factorial] at heval
  exact ⟨hne, by rwa [crossSymOfAntisym_eq_crossAntisymOfSym]⟩

/-- Idempotence of `symProjector`: `𝒮 𝒮 = 𝒮`. -/
theorem symProjector_mul_self {N D : ℕ} :
    (symProjector : Module.End ℂ (UndirQuantumSpace N D)) * symProjector = symProjector := by
  nth_rw 1 [symProjector_def]
  simp only [Algebra.smul_mul_assoc, Finset.sum_mul, symPermOp_mul_symProjector,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_smul]

/-- Idempotence of `antisymProjector`: `𝒜 𝒜 = 𝒜`. -/
theorem antisymProjector_mul_self {N D : ℕ} :
    (antisymProjector : Module.End ℂ (UndirQuantumSpace N D)) * antisymProjector =
      antisymProjector := by rw [antisymProjector_eq_symProjector, symProjector_mul_self]

/-- Characterization of `SymUnlabeledSubspace N D` as the `S_N`-invariant subspace. -/
theorem mem_symUnlabeledSubspace_iff {N D : ℕ} (ψ : UndirQuantumSpace N D) :
    ψ ∈ SymUnlabeledSubspace N D ↔ ∀ π : Equiv.Perm (Fin N), symPermOp π ψ = ψ := by
  refine ⟨by rintro ⟨x, rfl⟩ π; exact LinearMap.congr_fun (symPermOp_mul_symProjector π) x,
    fun h ↦ ⟨ψ, ?_⟩⟩
  simp only [symProjector, LinearMap.smul_apply, LinearMap.sum_apply, h, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_smul]

/-- Characterization of `AntisymUnlabeledSubspace N D` as the `S_N`-sign-covariant subspace. -/
theorem mem_antisymUnlabeledSubspace_iff {N D : ℕ} (ψ : UndirQuantumSpace N D) :
    ψ ∈ AntisymUnlabeledSubspace N D ↔
      ∀ π : Equiv.Perm (Fin N), antisymPermOp π ψ = ((Equiv.Perm.sign π : ℤ) : ℂ) • ψ := by
  rw [AntisymUnlabeledSubspace, antisymProjector_eq_symProjector, ← SymUnlabeledSubspace,
    mem_symUnlabeledSubspace_iff]
  refine forall_congr' fun π ↦ ?_
  rw [antisymPermOp_eq_smul_symPermOp, LinearMap.smul_apply]
  have hsgn : (((Equiv.Perm.sign π : ℤ) : ℂ)) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective _ hsgn h⟩

/-- Self-adjointness of `symProjector` with respect to the inner product. -/
theorem inner_symProjector_left {N D : ℕ} (x y : UndirQuantumSpace N D) :
    inner ℂ (symProjector x) y = inner ℂ x (symProjector y) := by
  simp only [symProjector, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum, map_inv₀, Complex.conj_natCast]; congr 1
  have hadj (π : Equiv.Perm (Fin N)) :
      inner ℂ (symPermOp π x) y = inner ℂ x (symPermOp π⁻¹ y) := by
    rw [← inner_symPermOp π⁻¹ (symPermOp π x) y, ← mul_apply_eq_comp, ← symPermOp_mul,
      inv_mul_cancel, symPermOp_one]; rfl
  simp_rw [hadj]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) (fun σ ↦ inner ℂ x (symPermOp σ y))

/-- Self-adjointness of `antisymProjector` with respect to the inner product. -/
theorem inner_antisymProjector_left {N D : ℕ} (x y : UndirQuantumSpace N D) :
    inner ℂ (antisymProjector x) y = inner ℂ x (antisymProjector y) := by
  rw [antisymProjector_eq_symProjector, inner_symProjector_left]

/-- Exact squared-norm identity for a projected basis ket: `⟪𝒜 |c⟩, 𝒜 |c⟩⟫ = |Γ(|c⟩)| / N!`. -/
theorem inner_antisymProjector_undirKet {N D : ℕ} (c : UndirMultigraphConfig N D) :
    inner ℂ (antisymProjector (undirKet c)) (antisymProjector (undirKet c)) =
      (Nat.card (antisymQuantumAut (undirKet c)) : ℂ) / (N.factorial : ℂ) := by
  classical
  rw [inner_antisymProjector_left, ← mul_apply_eq_comp, antisymProjector_mul_self,
    antisymProjector_eq_symProjector, antisymQuantumAut_undirKet_eq_sym]
  simp only [symProjector, LinearMap.smul_apply, LinearMap.sum_apply, symPermOp_undirKet,
    inner_smul_right, inner_sum, inner_undirKet, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_eq_div]
  congr 2; rw [← card_stab_undirConfig]; congr 1; ext π; simp [eq_comm]

/-- Every labeled multigraph basis ket `|c⟩` survives `antisymProjector` (`𝒜 |c⟩ ≠ 0`). -/
theorem antisymProjector_undirKet_ne_zero {N D : ℕ} (c : UndirMultigraphConfig N D) :
    antisymProjector (undirKet c) ≠ 0 := fun h0 ↦ by
  have hnorm := inner_antisymProjector_undirKet c; rw [h0, inner_zero_left] at hnorm
  exact div_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) hnorm.symm

/-- `⟪𝒜 |c⟩, 𝒜 |c⟩⟫ = 1 / N!` holds if and only if `|Γ(|c⟩)| = 1`. -/
theorem inner_antisymProjector_undirKet_eq_inv_factorial_iff {N D : ℕ}
    (c : UndirMultigraphConfig N D) :
    inner ℂ (antisymProjector (undirKet c)) (antisymProjector (undirKet c)) =
      1 / (N.factorial : ℂ) ↔ Nat.card (antisymQuantumAut (undirKet c)) = 1 := by
  rw [inner_antisymProjector_undirKet,
    div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
  exact_mod_cast Iff.rfl

/-- Counterexample on `fig4CycleConfig` (`N = 4, D = 3`, `|Γ| = 8`): `⟪𝒜 |G⟩, 𝒜 |G⟩⟫ = 1 / 3`. -/
theorem inner_antisymProjector_fig4_ne :
    inner ℂ (undirKet fig4CycleConfig) (undirKet fig4CycleConfig) = 1 ∧
    inner ℂ (antisymProjector (undirKet fig4CycleConfig))
      (antisymProjector (undirKet fig4CycleConfig)) = 1 / 3 ∧
    inner ℂ (antisymProjector (undirKet fig4CycleConfig))
      (antisymProjector (undirKet fig4CycleConfig)) ≠ 1 / ((4).factorial : ℂ) := by
  have hnorm : inner ℂ (antisymProjector (undirKet fig4CycleConfig))
      (antisymProjector (undirKet fig4CycleConfig)) = 1 / 3 := by
    rw [inner_antisymProjector_undirKet, fig4_dihedral_cycle_benchmark.1]; norm_num
  exact ⟨by rw [inner_undirKet]; simp, hnorm, by rw [hnorm]; norm_num [Nat.factorial]⟩

end Papers.arxiv_2509_08296
