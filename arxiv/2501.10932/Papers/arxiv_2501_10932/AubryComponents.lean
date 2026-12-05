module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10932.ManePotential

/-!
# Aubry Equivalence Relation, Irreducible Components, and External Costs (`arXiv:2501.10932`)

Formalizes the second half of Section 2.1 of Leplaideur (`arXiv:2501.10932`, lines 501–624):
- Lemma `lem-AonOm` (`potential_eq_zero_of_mem_aubrySet`).
- Lemma `lem-equivrel` and $\sigma$-invariance (`aubryRel` equivalence relation on $\Omega$,
  `shift_mem_aubryRel`, `shift_mem_aubrySet`, `mapsTo_shift_irreducibleComponent`,
  `surjOn_shift_irreducibleComponent`), plus nonemptiness of $\Omega$
  (`aubrySet_nonempty_of_calibrated`, `aubrySet_nonempty`).
- Lemma `lem-siinul` (`externalCost_self_lt_zero`).
- Lemma `lem-irreclosed` (`isClosed_irreducibleComponent`, `isCompact_irreducibleComponent`).
- Lemma `lem-finitcosts3` (`ne_univ_irreducibleComponent_of_exists_ne_zero`,
  `externalCost_nonpos`, `externalCost_ne_bot`).
- Lemma `lem-bonnesuite` (`exists_seq_tendsto_manePotential`).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10932

section AubrySetAndEquivRel

variable {ι : Type*}

private lemma bddAbove_calibrated_range {T : ι → ι → Prop}
    {A u : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hu : Dynamics.IsOneSidedHolder (1 / 2) u)
    (x : Dynamics.OneSidedMarkovSpace T) :
    BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace T ↦
      ⨆ (_ : Dynamics.oneSidedMarkovShift T z = x), ((A z + u z : ℝ) : WithBot ℝ)) := by
  refine ⟨((Dynamics.oneSidedSupNorm A + Dynamics.oneSidedSupNorm u : ℝ) : WithBot ℝ), ?_⟩
  rintro _ ⟨z, rfl⟩
  refine ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
  linarith [(abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA z)).2,
    (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hu z)).2]

/-- **Lemma `lem-AonOm`**: the potential $A$ vanishes identically on the Aubry set $\Omega$. -/
theorem potential_eq_zero_of_mem_aubrySet {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {x : Dynamics.OneSidedMarkovSpace T}
    (hx : x ∈ aubrySet T A) :
    A x = 0 := by
  refine le_antisymm (hA_nonpos x) (le_of_forall_pos_le_add fun η hη ↦ ?_)
  let ε := η / (Dynamics.oneSidedHolderSeminorm (1 / 2) A + 1)
  have hε : 0 < ε := div_pos hη (add_pos_of_nonneg_of_pos
    (Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A) zero_lt_one)
  have h0 : (0 : WithBot ℝ) ≤ manePotentialEps T A ε x x := by
    rw [← mem_aubrySet_iff.mp hx]; exact manePotential_le_manePotentialEps T A hε x x
  have hle : manePotentialEps T A ε x x ≤ ((A x + η : ℝ) : WithBot ℝ) := by
    rw [manePotentialEps_def]
    refine ciSup_le' fun n ↦ ciSup_le' fun hn ↦ ciSup_le' fun z ↦
      ciSup_le' fun _ ↦ ciSup_le' fun hdist ↦ ?_
    exact WithBot.coe_le_coe.mpr
      ((birkhoffSum_le_apply_of_nonpos hA_nonpos hn z).trans
        (apply_le_add_of_sftDist_lt hA hη hdist))
  exact WithBot.coe_le_coe.mp (h0.trans hle)

/-- **Lemma `lem-equivrel`** (reflexivity on $\Omega$): $x \in \Omega \implies x \sim x$. -/
lemma aubryRel_refl_of_mem_aubrySet {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} {x : Dynamics.OneSidedMarkovSpace T}
    (hx : x ∈ aubrySet T A) :
    aubryRel T A x x := by
  rw [aubryRel_iff, mem_aubrySet_iff.mp hx, add_zero]

/-- **Lemma `lem-equivrel`** (symmetry): $x \sim y \implies y \sim x$. -/
lemma aubryRel_symm {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    {x y : Dynamics.OneSidedMarkovSpace T} (hxy : aubryRel T A x y) :
    aubryRel T A y x := by
  rw [aubryRel_iff] at hxy ⊢; rwa [add_comm]

/-- **Lemma `lem-equivrel`** (transitivity): $x \sim y$ and $y \sim z \implies x \sim z$. -/
theorem aubryRel_trans {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {x y z : Dynamics.OneSidedMarkovSpace T}
    (hxy : aubryRel T A x y) (hyz : aubryRel T A y z) :
    aubryRel T A x z := by
  rw [aubryRel_iff] at hxy hyz ⊢
  have hsum_le := withBot_add_nonpos
    (manePotential_nonpos hA_nonpos x z) (manePotential_nonpos hA_nonpos z x)
  have hge_zero : (0 : WithBot ℝ) ≤ manePotential T A x z + manePotential T A z x := by
    calc (0 : WithBot ℝ) = (0 : WithBot ℝ) + (0 : WithBot ℝ) := by simp
      _ = (manePotential T A x y + manePotential T A y x) +
            (manePotential T A y z + manePotential T A z y) := by rw [hxy, hyz]
      _ = (manePotential T A x y + manePotential T A y z) +
            (manePotential T A z y + manePotential T A y x) := by ac_rfl
      _ ≤ manePotential T A x z + manePotential T A z x :=
          add_le_add (manePotential_add_le hA hA_nonpos x y z)
            (manePotential_add_le hA hA_nonpos z y x)
  exact le_antisymm hsum_le hge_zero

/-- If $x \sim y$, then $x \in \Omega$. -/
lemma mem_aubrySet_of_aubryRel {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {x y : Dynamics.OneSidedMarkovSpace T} (hxy : aubryRel T A x y) :
    x ∈ aubrySet T A := by
  have hxx : aubryRel T A x x := aubryRel_trans hA hA_nonpos hxy (aubryRel_symm hxy)
  rw [mem_aubrySet_iff]
  exact (withBot_eq_zero_of_nonpos_add_eq_zero
    (manePotential_nonpos hA_nonpos x x) (manePotential_nonpos hA_nonpos x x)
    (aubryRel_iff.mp hxx)).1

/-- If $x \sim y$, then $y \in \Omega$. -/
lemma mem_aubrySet_right_of_aubryRel {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {x y : Dynamics.OneSidedMarkovSpace T}
    (hxy : aubryRel T A x y) :
    y ∈ aubrySet T A :=
  mem_aubrySet_of_aubryRel hA hA_nonpos (aubryRel_symm hxy)

/-- Forward $\sigma$-invariance of `aubryRel`: every $x \in \Omega$ satisfies $x \sim \sigma(x)$. -/
theorem shift_mem_aubryRel {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ aubrySet T A) :
    aubryRel T A x (Dynamics.oneSidedMarkovShift T x) := by
  rw [aubryRel_iff]
  have hx_shift : manePotential T A x (Dynamics.oneSidedMarkovShift T x) = 0 := by
    rw [manePotential_eq_of_shift hA hA_nonpos rfl,
      potential_eq_zero_of_mem_aubrySet hA hA_nonpos hx, WithBot.coe_zero]
  have hshift_x : manePotential T A (Dynamics.oneSidedMarkovShift T x) x = 0 := by
    refine le_antisymm (manePotential_nonpos hA_nonpos _ _) ?_
    refine (le_manePotential_iff_of_nonpos le_rfl).mpr ?_
    intro ε hε
    refine manePotentialEps_le_coe_of_forall_pos fun η hη ↦ ?_
    obtain ⟨N, hN'⟩ := exists_two_zpow_lt hε
    obtain ⟨M, z, hM2, _, hz_shift, hz_dist, hz_sum⟩ :=
      exists_return_orbit_of_mem_aubrySet hA hA_nonpos hx
        (by positivity : 0 < (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) 2 (by positivity : 0 < η / 2)
    let w := Dynamics.oneSidedMarkovShift T z
    have hw_shift : (Dynamics.oneSidedMarkovShift T)^[M - 1] w = x := by
      dsimp [w]
      have hM_eq : (M - 1).succ = M := by omega
      rw [← Function.iterate_succ_apply (Dynamics.oneSidedMarkovShift T), hM_eq, hz_shift]
    have hw_dist : sftDist (Dynamics.oneSidedMarkovShift T x) w < ε := by
      have hxz_agree : Dynamics.OneSidedAgreesUpTo (N + 2) x z := sftDist_lt_pow_iff.mp hz_dist
      exact (sftDist_le_pow_iff.mpr fun k hk ↦ hxz_agree (k + 1) (by omega)).trans_lt hN'
    have hw_sum : -η ≤ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M - 1) w := by
      have hdecomp : birkhoffSum (Dynamics.oneSidedMarkovShift T) A M z =
          A z + birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M - 1) w := by
        have hM_eq : M = (M - 1) + 1 := by omega
        conv_lhs => rw [hM_eq]; simp only [birkhoffSum_succ', Pi.add_apply, Function.comp_apply, w]
      linarith [hA_nonpos z]
    exact (WithBot.coe_le_coe.mpr (by linarith)).trans
      (birkhoffSum_le_manePotentialEps hA_nonpos (by omega : 1 ≤ M - 1) hw_shift hw_dist)
  rw [hx_shift, hshift_x, add_zero]

/-- Forward $\sigma$-invariance of the Aubry set $\Omega$. -/
theorem shift_mem_aubrySet {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ aubrySet T A) :
    Dynamics.oneSidedMarkovShift T x ∈ aubrySet T A :=
  mem_aubrySet_right_of_aubryRel hA hA_nonpos (shift_mem_aubryRel hA hA_nonpos hx)

/-- Forward $\sigma$-invariance of every irreducible component $C$ of $\Omega$. -/
theorem mapsTo_shift_irreducibleComponent {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC : IsIrreducibleComponent T A C) :
    Set.MapsTo (Dynamics.oneSidedMarkovShift T) C C := by
  obtain ⟨x₀, _, rfl⟩ := hC
  exact fun x hx ↦ aubryRel_trans hA hA_nonpos hx
    (shift_mem_aubryRel hA hA_nonpos (mem_aubrySet_right_of_aubryRel hA hA_nonpos hx))

/-- Backward surjectivity $\sigma(C) = C$ on every irreducible component $C$ of $\Omega$. -/
theorem surjOn_shift_irreducibleComponent [Finite ι] {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC : IsIrreducibleComponent T A C) :
    Set.SurjOn (Dynamics.oneSidedMarkovShift T) C C := by
  obtain ⟨x₀, _, rfl⟩ := hC
  intro x hx
  have hx_mem : x ∈ aubrySet T A := mem_aubrySet_right_of_aubryRel hA hA_nonpos hx
  have hwit : ∀ n : ℕ, ∃ (k : ℕ) (w : Dynamics.OneSidedMarkovSpace T),
      1 ≤ k ∧ (Dynamics.oneSidedMarkovShift T)^[k] w = x ∧
        sftDist x w < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ∧
        -(1 / ((n : ℝ) + 1)) < birkhoffSum (Dynamics.oneSidedMarkovShift T) A k w := fun n ↦ by
    simpa only [zero_sub] using exists_witness_of_eq_coe hA_nonpos (mem_aubrySet_iff.mp hx_mem)
      (by positivity : 0 < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) (by positivity : 0 < 1 / ((n : ℝ) + 1))
  let k : ℕ → ℕ := fun n ↦ (hwit n).choose
  let w : ℕ → Dynamics.OneSidedMarkovSpace T := fun n ↦ (hwit n).choose_spec.choose
  have hk1 : ∀ n : ℕ, 1 ≤ k n := fun n ↦ (hwit n).choose_spec.choose_spec.1
  have hw_shift : ∀ n : ℕ, (Dynamics.oneSidedMarkovShift T)^[k n] (w n) = x :=
    fun n ↦ (hwit n).choose_spec.choose_spec.2.1
  have hw_dist : ∀ n : ℕ, sftDist x (w n) < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
    fun n ↦ (hwit n).choose_spec.choose_spec.2.2.1
  have hw_sum : ∀ n : ℕ, -(1 / ((n : ℝ) + 1)) <
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (w n) :=
    fun n ↦ (hwit n).choose_spec.choose_spec.2.2.2
  let zSeq : ℕ → Dynamics.OneSidedMarkovSpace T :=
    fun n ↦ (Dynamics.oneSidedMarkovShift T)^[k n - 1] (w n)
  have hzSeq_shift : ∀ n : ℕ, Dynamics.oneSidedMarkovShift T (zSeq n) = x := fun n ↦ by
    dsimp [zSeq]
    have hk_eq : (k n - 1).succ = k n := by have := hk1 n; omega
    rw [← Function.iterate_succ_apply' (Dynamics.oneSidedMarkovShift T), hk_eq, hw_shift n]
  obtain ⟨a, ha_inf_inst⟩ := Finite.exists_infinite_fiber (fun n : ℕ ↦ (zSeq n).1 0)
  have ha_inf : {n : ℕ | (zSeq n).1 0 = a}.Infinite := Set.infinite_coe_iff.mp ha_inf_inst
  obtain ⟨n₀, hn₀⟩ := ha_inf.nonempty
  let z := zSeq n₀
  have hz_shift : Dynamics.oneSidedMarkovShift T z = x := hzSeq_shift n₀
  have hz_eq : ∀ n : ℕ, (zSeq n).1 0 = a → zSeq n = z := fun n hn ↦ by
    ext m; cases m with
    | zero => exact hn.trans hn₀.symm
    | succ m =>
      rw [← Dynamics.oneSidedMarkovShift_val_apply T (zSeq n) m, hzSeq_shift n,
        ← Dynamics.oneSidedMarkovShift_val_apply T z m, hz_shift]
  have hsum_step : ∀ n : ℕ, (zSeq n).1 0 = a →
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (w n) ≤ A z := fun n hn ↦ by
    have hk_eq : k n = (k n - 1) + 1 := by have := hk1 n; omega
    have hdecomp : birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (w n) =
        birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n - 1) (w n) + A z := by
      conv_lhs => rw [hk_eq]
      simp only [birkhoffSum_succ, Pi.add_apply, Function.comp_apply]
      have hzn : zSeq n = z := hz_eq n hn; dsimp [zSeq] at hzn; rw [hzn]
    have hprev : birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n - 1) (w n) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hA_nonpos _
    linarith
  have hinv_delta : ∀ (δ : ℝ) (N m : ℕ), 0 < δ → 1 / δ < (N : ℝ) → N ≤ m →
      1 / ((m : ℝ) + 1) < δ := fun δ N m hδ hN hm ↦ by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hgt : 1 / δ < (m : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N < m + 1))
    rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hδ] at hgt; linarith
  have hAz : A z = 0 := by
    refine le_antisymm (hA_nonpos z) (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨n, hn_mem, hn_gt⟩ := ha_inf.exists_gt N
    have h1 := hsum_step n hn_mem; have h2 := hinv_delta δ N n hδ hN (by omega : N ≤ n)
    linarith [hw_sum n]
  have hzx : manePotential T A z x = 0 := by
    rw [manePotential_eq_of_shift hA hA_nonpos hz_shift, hAz, WithBot.coe_zero]
  have hxz : manePotential T A x z = 0 := by
    refine le_antisymm (manePotential_nonpos hA_nonpos x z) ?_
    by_cases hinf2 : {n : ℕ | (zSeq n).1 0 = a ∧ 2 ≤ k n}.Infinite
    · have hex_gt : ∀ N : ℕ, ∃ n > N, (zSeq n).1 0 = a ∧ 2 ≤ k n := fun N ↦ by
        obtain ⟨n, hn, hgt⟩ := hinf2.exists_gt N; exact ⟨n, hgt, hn⟩
      let φ : ℕ → ℕ := Nat.rec (hex_gt 0).choose (fun _ prev ↦ (hex_gt prev).choose)
      have hφ_mem : ∀ m : ℕ, (zSeq (φ m)).1 0 = a ∧ 2 ≤ k (φ m) := fun m ↦ by
        cases m with
        | zero => exact (hex_gt 0).choose_spec.2
        | succ m => exact (hex_gt (φ m)).choose_spec.2
      have hφ_mono : StrictMono φ :=
        strictMono_nat_of_lt_succ fun m ↦ (hex_gt (φ m)).choose_spec.1
      have hdist_tendsto : Tendsto (fun m : ℕ ↦ sftDist x (w (φ m))) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ)) tendsto_const_nhds
          (tendsto_half_pow_add_one.comp hφ_mono.tendsto_atTop)
          (fun m ↦ sftDist_nonneg x (w (φ m))) fun m ↦ ?_
        dsimp only [Function.comp_apply]
        have hlt := hw_dist (φ m)
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at hlt; exact hlt.le
      refine manePotential_ge_of_frequently hA_nonpos hdist_tendsto
        (Eventually.of_forall fun m ↦ by have := (hφ_mem m).2; omega)
        (Eventually.of_forall fun m ↦ hz_eq (φ m) (hφ_mem m).1)
        (L := 0) fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩).frequently
      have hk_eq : k (φ m) = (k (φ m) - 1) + 1 := by have := (hφ_mem m).2; omega
      have hdecomp : birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k (φ m)) (w (φ m)) =
          birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k (φ m) - 1) (w (φ m)) + A z := by
        conv_lhs => rw [hk_eq]; simp only [birkhoffSum_succ, Pi.add_apply, Function.comp_apply]
        have hzm : zSeq (φ m) = z := hz_eq (φ m) (hφ_mem m).1; dsimp [zSeq] at hzm; rw [hzm]
      have hinv := hinv_delta δ N (φ m) hδ hN (hm.trans (hφ_mono.id_le m))
      linarith [hw_sum (φ m)]
    · have hinf1 : {n : ℕ | (zSeq n).1 0 = a ∧ k n = 1}.Infinite := by
        have hsplit : {n : ℕ | (zSeq n).1 0 = a} ⊆
            {n : ℕ | (zSeq n).1 0 = a ∧ 2 ≤ k n} ∪ {n : ℕ | (zSeq n).1 0 = a ∧ k n = 1} :=
          fun n hn ↦ by
            have := hk1 n
            if h2 : 2 ≤ k n then exact Or.inl ⟨hn, h2⟩ else exact Or.inr ⟨hn, by omega⟩
        exact (Set.infinite_union.mp (ha_inf.mono hsplit)).resolve_left hinf2
      have hdist0 : sftDist x z = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (sftDist_nonneg x z)
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
        obtain ⟨n, ⟨hn_a, hk_eq1⟩, hn_gt⟩ := hinf1.exists_gt N
        have hzn : w n = z := (show zSeq n = w n by simp [zSeq, hk_eq1]).symm.trans (hz_eq n hn_a)
        have hlt := hw_dist n
        rw [hzn, zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at hlt
        linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num) (by omega : N ≤ n + 1)]
      rw [← sftDist_eq_zero_iff.mp hdist0, mem_aubrySet_iff.mp hx_mem]
  refine ⟨z, aubryRel_trans hA hA_nonpos hx ?_, hz_shift⟩
  rw [aubryRel_iff, hxz, hzx, add_zero]

/-- Existence of a calibrated subaction implies nonemptiness of the Aubry set $\Omega$. -/
theorem aubrySet_nonempty_of_calibrated [Finite ι] {T : ι → ι → Prop}
    [hne : Nonempty (Dynamics.OneSidedMarkovSpace T)]
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {u : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hu : IsCalibratedSubaction T A u) :
    (aubrySet T A).Nonempty := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨x_init⟩ := hne
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) := ⟨x_init⟩
  have : Nonempty ι := ⟨x_init.1 0⟩
  let ψ := Dynamics.calibratedPotential T A u 0
  have hψ_holder : Dynamics.IsOneSidedHolder (1 / 2) ψ :=
    Dynamics.isOneSidedHolder_calibratedPotential hA hu.1 0
  have hψ_nonpos : ∀ y, ψ y ≤ 0 := fun y ↦ by
    have hle : ((A y + u y : ℝ) : WithBot ℝ) ≤
        (u (Dynamics.oneSidedMarkovShift T y) : WithBot ℝ) := by
      rw [← hu.2 (Dynamics.oneSidedMarkovShift T y)]
      refine (le_ciSup (bddAbove_calibrated_range hA hu.1
        (Dynamics.oneSidedMarkovShift T y)) y).trans' ?_
      rw [ciSup_pos rfl]
    have hreal := WithBot.coe_le_coe.mp hle
    change A y + u y - u (Dynamics.oneSidedMarkovShift T y) - 0 ≤ 0; linarith
  have hcal : ∀ x : Dynamics.OneSidedMarkovSpace T,
      ∃ (a : ι) (h : T a (x.1 0)), ψ (Dynamics.oneSidedMarkovCons a x h) = 0 := fun x ↦ by
    have hmax : ∃ a : ι, ∃ h : T a (x.1 0),
        A (Dynamics.oneSidedMarkovCons a x h) + u (Dynamics.oneSidedMarkovCons a x h) = u x := by
      by_contra hno; push Not at hno
      have hlt : (⨆ (z : Dynamics.OneSidedMarkovSpace T)
          (_ : Dynamics.oneSidedMarkovShift T z = x), ((A z + u z : ℝ) : WithBot ℝ)) <
          (u x : WithBot ℝ) := by
        let f : ι → WithBot ℝ := fun a ↦
          if h : T a (x.1 0) then
            ((A (Dynamics.oneSidedMarkovCons a x h) + u (Dynamics.oneSidedMarkovCons a x h) : ℝ) :
              WithBot ℝ)
          else ⊥
        have hsup_le : (⨆ (z : Dynamics.OneSidedMarkovSpace T)
            (_ : Dynamics.oneSidedMarkovShift T z = x), ((A z + u z : ℝ) : WithBot ℝ)) ≤
            ⨆ a : ι, f a := by
          refine ciSup_le' fun z ↦ ciSup_le' fun hz ↦ ?_
          obtain ⟨hstep, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hz
          have hf_eq : f (z.1 0) = ((A z + u z : ℝ) : WithBot ℝ) := by
            dsimp [f]; rw [dite_eq_left hstep, hz_eq]
          rw [← hf_eq]; exact le_ciSup (Finite.bddAbove_range f) (z.1 0)
        obtain ⟨a₀, ha₀⟩ := Finite.exists_max f
        have hlt_a₀ : f a₀ < (u x : WithBot ℝ) := by
          dsimp [f]; split_ifs with h
          · rw [← WithBot.coe_add, WithBot.coe_lt_coe]
            refine lt_of_le_of_ne ?_ (hno a₀ h)
            have hle : A (Dynamics.oneSidedMarkovCons a₀ x h) +
                u (Dynamics.oneSidedMarkovCons a₀ x h) -
                u (Dynamics.oneSidedMarkovShift T (Dynamics.oneSidedMarkovCons a₀ x h)) - 0 ≤ 0 :=
              hψ_nonpos (Dynamics.oneSidedMarkovCons a₀ x h)
            rw [shift_oneSidedMarkovCons] at hle; linarith
          · simp
        exact hsup_le.trans_lt ((ciSup_le' ha₀).trans_lt hlt_a₀)
      rw [hu.2 x] at hlt; exact lt_irrefl _ hlt
    obtain ⟨a, h, heq⟩ := hmax
    refine ⟨a, h, ?_⟩
    change A (Dynamics.oneSidedMarkovCons a x h) + u (Dynamics.oneSidedMarkovCons a x h) -
      u (Dynamics.oneSidedMarkovShift T (Dynamics.oneSidedMarkovCons a x h)) - 0 = 0
    rw [shift_oneSidedMarkovCons]; linarith
  let K := Dynamics.groundStateSet T ψ
  let 𝒮 : Set (Set (Dynamics.OneSidedMarkovSpace T)) :=
    {F | F.Nonempty ∧ IsClosed F ∧ F ⊆ K ∧ Set.MapsTo (Dynamics.oneSidedMarkovShift T) F F}
  have hK_mem : K ∈ 𝒮 :=
    ⟨Dynamics.groundStateSet_nonempty_of_calibrated (by norm_num : (1 / 2 : ℝ) < 1) hψ_holder hcal,
      Dynamics.isClosed_groundStateSet (hψ_holder.continuous (by norm_num)),
      Subset.rfl, fun _ hx ↦ Dynamics.groundStateSet_shift_invariant hx⟩
  obtain ⟨M, _, hM_mem, hM_min⟩ := zorn_superset_nonempty 𝒮 (fun 𝒞 h𝒞_sub h𝒞_chain h𝒞_ne ↦ by
    have : Nonempty 𝒞 := h𝒞_ne.to_subtype
    refine ⟨⋂₀ 𝒞, ⟨?_, isClosed_sInter fun F hF ↦ (h𝒞_sub hF).2.1, ?_, ?_⟩,
      fun F hF ↦ sInter_subset_of_mem hF⟩
    · have hdir : DirectedOn (· ⊇ ·) 𝒞 := fun F₁ hF₁ F₂ hF₂ ↦ by
        rcases h𝒞_chain.total hF₁ hF₂ with h | h
        · exact ⟨F₁, hF₁, Subset.rfl, h⟩
        · exact ⟨F₂, hF₂, h, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun F hF ↦ (h𝒞_sub hF).1) (fun F hF ↦ (h𝒞_sub hF).2.1.isCompact)
        (fun F hF ↦ (h𝒞_sub hF).2.1)
    · obtain ⟨F₀, hF₀⟩ := h𝒞_ne; exact (sInter_subset_of_mem hF₀).trans (h𝒞_sub hF₀).2.2.1
    · intro x hx; rw [mem_sInter] at hx ⊢; exact fun F hF ↦ (h𝒞_sub hF).2.2.2 (hx F hF)) K hK_mem
  obtain ⟨x, hxM⟩ := hM_mem.1
  let orb := Set.range fun k : ℕ ↦ (Dynamics.oneSidedMarkovShift T)^[k + 1] x
  let M' := closure orb
  have hM'_sub : M' ⊆ M :=
    closure_minimal (by rintro _ ⟨k, rfl⟩; exact hM_mem.2.2.2.iterate (k + 1) hxM) hM_mem.2.1
  have hM'_mem : M' ∈ 𝒮 := by
    refine ⟨⟨Dynamics.oneSidedMarkovShift T x, subset_closure ⟨0, rfl⟩⟩, isClosed_closure,
      hM'_sub.trans hM_mem.2.2.1, fun y hy ↦ ?_⟩
    refine closure_mono ?_
      (image_closure_subset_closure_image (Dynamics.continuous_oneSidedMarkovShift T) ⟨y, hy, rfl⟩)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
  have hxM' : x ∈ M' := hM_min hM'_mem hM'_sub hxM
  have hxK : x ∈ K := hM_mem.2.2.1 hxM
  have hbirk : ∀ m : ℕ,
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A m x =
        u ((Dynamics.oneSidedMarkovShift T)^[m] x) - u x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [birkhoffSum_succ, Pi.add_apply, Function.comp_apply, ih]
      have hψm : A ((Dynamics.oneSidedMarkovShift T)^[m] x) +
          u ((Dynamics.oneSidedMarkovShift T)^[m] x) -
          u (Dynamics.oneSidedMarkovShift T ((Dynamics.oneSidedMarkovShift T)^[m] x)) - 0 = 0 :=
        Dynamics.mem_groundStateSet_iff.mp hxK m
      rw [← Function.iterate_succ_apply' (Dynamics.oneSidedMarkovShift T)] at hψm; linarith
  have hrec : ∀ n : ℕ, ∃ m : ℕ, 1 ≤ m ∧
      Dynamics.OneSidedAgreesUpTo (n + 1) ((Dynamics.oneSidedMarkovShift T)^[m] x) x := fun n ↦ by
    obtain ⟨_, hyU, k, rfl⟩ := mem_closure_iff.mp hxM'
      {y | Dynamics.OneSidedAgreesUpTo (n + 1) x y}
      (isOpen_oneSidedAgreesUpTo (n + 1) x) (fun _ _ ↦ rfl)
    exact ⟨k + 1, by omega, fun j hj ↦ (hyU j hj).symm⟩
  let mSeq : ℕ → ℕ := fun n ↦ (hrec n).choose
  have hm_ge1 : ∀ n, 1 ≤ mSeq n := fun n ↦ (hrec n).choose_spec.1
  have hm_agree : ∀ n,
      Dynamics.OneSidedAgreesUpTo (n + 1) ((Dynamics.oneSidedMarkovShift T)^[mSeq n] x) x :=
    fun n ↦ (hrec n).choose_spec.2
  let ξ : ℕ → Dynamics.OneSidedMarkovSpace T := fun n ↦
    Dynamics.oneSidedPrefixCons (fun i : Fin (mSeq n) ↦ x.1 i.1) x
      ⟨fun k _ ↦ x.2 k, fun _ ↦ by
        have hm_eq : mSeq n - 1 + 1 = mSeq n := by have := hm_ge1 n; omega
        have hstep := x.2 (mSeq n - 1)
        have h0 : x.1 (mSeq n) = x.1 0 := by
          have ha := hm_agree n 0 (by omega)
          rwa [Dynamics.oneSidedMarkovShift_iterate_val_apply, zero_add] at ha
        rwa [hm_eq, h0] at hstep⟩
  have hξ_shift : ∀ n, (Dynamics.oneSidedMarkovShift T)^[mSeq n] (ξ n) = x :=
    fun n ↦ Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons _ _ _
  have hξ_agree : ∀ n, Dynamics.OneSidedAgreesUpTo (mSeq n + (n + 1)) (ξ n) x := by
    intro n k hk; by_cases hkm : k < mSeq n
    · exact Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hkm
    · have hge : mSeq n ≤ k := Nat.not_lt.mp hkm
      refine (Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge).trans ?_
      have ha := hm_agree n (k - mSeq n) (by omega)
      rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, Nat.sub_add_cancel hge] at ha
      exact ha.symm
  have hξ_dist : Tendsto (fun n ↦ sftDist x (ξ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ)) tendsto_const_nhds
      tendsto_half_pow_add_one (fun n ↦ sftDist_nonneg x (ξ n)) fun n ↦ ?_
    have hle : sftDist x (ξ n) ≤ (2 : ℝ) ^ (-((mSeq n + (n + 1) : ℕ) : ℤ)) :=
      sftDist_le_pow_iff.mpr fun k hk ↦ (hξ_agree n k hk).symm
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at hle
    exact hle.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hξ_sum : Tendsto
      (fun n ↦ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (mSeq n) (ξ n)) atTop (𝓝 0) := by
    have hu_lim : Tendsto
        (fun n ↦ u ((Dynamics.oneSidedMarkovShift T)^[mSeq n] x) - u x) atTop (𝓝 0) := by
      rw [← sub_self (u x)]
      refine ((hu.1.continuous (by norm_num)).tendsto x |>.comp ?_).sub tendsto_const_nhds
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      exact fun k ↦ tendsto_nhds_of_eventually_eq
        (eventually_atTop.mpr ⟨k, fun n hn ↦ hm_agree n k (by omega)⟩)
    have hdiff_lim : Tendsto
        (fun n ↦ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (mSeq n) (ξ n) -
          (u ((Dynamics.oneSidedMarkovShift T)^[mSeq n] x) - u x)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound_lim : Tendsto
          (fun n : ℕ ↦ Dynamics.oneSidedHolderSeminorm (1 / 2) A * (1 / 2 : ℝ) ^ (n + 1))
          atTop (𝓝 0) := by
        simpa using Tendsto.mul
          (tendsto_const_nhds (x := Dynamics.oneSidedHolderSeminorm (1 / 2) A))
          tendsto_half_pow_add_one
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ)) tendsto_const_nhds
        hbound_lim (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [Real.norm_eq_abs, ← hbirk (mSeq n)]
      convert abs_birkhoffSum_sub_le_of_agreesUpTo_add hA (hξ_agree n) using 1
      congr 1; rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    simpa using hdiff_lim.add hu_lim
  have h0_le : (0 : WithBot ℝ) ≤ manePotential T A x x :=
    manePotential_ge_of_frequently hA_nonpos hξ_dist (Eventually.of_forall hm_ge1)
      (Eventually.of_forall hξ_shift) fun δ hδ ↦
        ((hξ_sum.eventually (lt_mem_nhds (by linarith : -δ < 0))).mono
          (fun _ h ↦ by linarith)).frequently
  exact ⟨x, mem_aubrySet_iff.mpr (le_antisymm (manePotential_nonpos hA_nonpos x x) h0_le)⟩

/-- Nonemptiness of the Aubry set $\Omega$ under the standing assumptions of Section 2.1
(primitive SFT $T$, $(1/2)$-Hölder nonpositive potential $A$ with $m(A) = 0$). -/
theorem aubrySet_nonempty [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0) :
    (aubrySet T A).Nonempty := by
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) :=
    Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨u, hu_holder, hu_cal⟩ :=
    Dynamics.exists_calibrated_subaction_of_isPrimitive hprim (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hA
  refine aubrySet_nonempty_of_calibrated hA hA_nonpos ⟨hu_holder, fun x ↦ ?_⟩
  have h1 := (hu_cal x).1; have h2 := (hu_cal x).2
  rw [hmA, zero_add] at h1 h2
  refine le_antisymm (ciSup_le' fun z ↦ ciSup_le' fun hz ↦ ?_) ?_
  · obtain ⟨hstep, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hz
    have hle := h1 (z.1 0) hstep; rw [hz_eq] at hle; exact WithBot.coe_le_coe.mpr hle
  · obtain ⟨a, hstep, heq⟩ := h2
    rw [← heq]
    refine (le_ciSup (bddAbove_calibrated_range hA hu_holder x)
      (Dynamics.oneSidedMarkovCons a x hstep)).trans' ?_
    rw [ciSup_pos (shift_oneSidedMarkovCons a x hstep)]

end AubrySetAndEquivRel

section IrreducibleComponentsAndCosts

variable {ι : Type*}

/-- **Lemma `lem-siinul`**: for every irreducible component $\Omega_i$,
$S^{\mathrm{ext}}(i, i) < 0$. -/
theorem externalCost_self_lt_zero [Finite ι] {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC : IsIrreducibleComponent T A C) :
    externalCost T A C C < (0 : WithBot ℝ) := by
  classical
  obtain ⟨x₀, hx₀, rfl⟩ := hC
  let C' := {y | aubryRel T A x₀ y}
  have hx₀C : x₀ ∈ C' := aubryRel_refl_of_mem_aubrySet hx₀
  rw [externalCost_def]
  have hiInf_le : (⨅ x ∈ C', ⨆ (z : Dynamics.OneSidedMarkovSpace T)
      (_ : Dynamics.oneSidedMarkovShift T z = x) (_ : z ∉ C') (y ∈ C'),
      manePotential T A y z + (A z : WithBot ℝ)) ≤
      ⨆ (z : Dynamics.OneSidedMarkovSpace T)
        (_ : Dynamics.oneSidedMarkovShift T z = x₀) (_ : z ∉ C') (y ∈ C'),
        manePotential T A y z + (A z : WithBot ℝ) := by
    refine (ciInf_le' (fun x ↦ ⨅ (_ : x ∈ C'), ⨆ (z : Dynamics.OneSidedMarkovSpace T)
      (_ : Dynamics.oneSidedMarkovShift T z = x) (_ : z ∉ C') (y ∈ C'),
      manePotential T A y z + (A z : WithBot ℝ)) x₀).trans ?_
    rw [ciInf_pos hx₀C]
  refine hiInf_le.trans_lt ?_
  let f : ι → WithBot ℝ := fun a ↦
    if h : ∃ (hstep : T a (x₀.1 0)), Dynamics.oneSidedMarkovCons a x₀ hstep ∉ C' then
      let z := Dynamics.oneSidedMarkovCons a x₀ h.choose
      manePotential T A x₀ z + (A z : WithBot ℝ)
    else ⊥
  have hsup_le : (⨆ (z : Dynamics.OneSidedMarkovSpace T)
      (_ : Dynamics.oneSidedMarkovShift T z = x₀) (_ : z ∉ C') (y ∈ C'),
      manePotential T A y z + (A z : WithBot ℝ)) ≤ ⨆ a : ι, f a := by
    refine ciSup_le' fun z ↦ ciSup_le' fun hz ↦ ciSup_le' fun hzC ↦
      ciSup_le' fun y ↦ ciSup_le' fun hyC ↦ ?_
    obtain ⟨hstep, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hz
    have hex : ∃ (hstep : T (z.1 0) (x₀.1 0)),
        Dynamics.oneSidedMarkovCons (z.1 0) x₀ hstep ∉ C' := ⟨hstep, by rwa [hz_eq]⟩
    have hf_eq : f (z.1 0) = manePotential T A x₀ z + (A z : WithBot ℝ) := by
      dsimp [f]; rw [dite_eq_left hex]
      have hcons : Dynamics.oneSidedMarkovCons (z.1 0) x₀ hex.choose = z := by
        ext k; cases k with
        | zero => simp [Dynamics.oneSidedMarkovCons_def]
        | succ k =>
          rw [← Dynamics.oneSidedMarkovShift_val_apply T z k, hz]
          simp [Dynamics.oneSidedMarkovCons_def]
      rw [hcons]
    rw [(manePotential_eq_of_aubryRel hA hA_nonpos hyC z).symm, ← hf_eq]
    exact le_ciSup (Finite.bddAbove_range f) (z.1 0)
  have : Nonempty ι := ⟨x₀.1 0⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max f
  refine hsup_le.trans_lt ((ciSup_le' ha₀).trans_lt ?_)
  dsimp [f]; split_ifs with hex
  · set z := Dynamics.oneSidedMarkovCons a₀ x₀ hex.choose
    have hnonpos := withBot_add_nonpos
      (manePotential_nonpos hA_nonpos x₀ z) (WithBot.coe_le_coe.mpr (hA_nonpos z))
    refine lt_of_le_of_ne hnonpos fun heq0 ↦ ?_
    obtain ⟨hx₀z0, hAz_coe0⟩ := withBot_eq_zero_of_nonpos_add_eq_zero
      (manePotential_nonpos hA_nonpos x₀ z) (WithBot.coe_le_coe.mpr (hA_nonpos z)) heq0
    have hzx0 : manePotential T A z x₀ = 0 := by
      rw [manePotential_eq_of_shift hA hA_nonpos (shift_oneSidedMarkovCons a₀ x₀ hex.choose),
        WithBot.coe_eq_coe.mp hAz_coe0, WithBot.coe_zero]
    apply hex.choose_spec
    rw [mem_ofPred_eq, aubryRel_iff, hx₀z0, hzx0, add_zero]
  · simp

/-- **Lemma `lem-irreclosed`** (closedness): every irreducible component of $\Omega$ is closed. -/
theorem isClosed_irreducibleComponent [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC : IsIrreducibleComponent T A C) :
    IsClosed C := by
  refine IsSeqClosed.isClosed fun seq y hseqC hseq_lim ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hC
  obtain ⟨L, hL_nn, hlip⟩ := lipschitz_manePotential_of_mem_aubrySet hprim hA hA_nonpos
  have hdist_lim := tendsto_sftDist_zero_of_tendsto hseq_lim
  have hxy0 : manePotential T A x y = 0 := by
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp
      (manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hx y)
    have hr_le0 : r ≤ 0 := WithBot.coe_le_coe.mp (hr ▸ manePotential_nonpos hA_nonpos x y)
    have hr_ge0 : 0 ≤ r := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp hdist_lim (δ / (L + 1)) (by positivity))
      have hdist : sftDist y (seq N) < δ / (L + 1) := by
        simpa [Real.dist_eq, abs_of_nonneg (sftDist_nonneg y (seq N))] using hN N le_rfl
      obtain ⟨hxz0, _⟩ := withBot_eq_zero_of_nonpos_add_eq_zero
        (manePotential_nonpos hA_nonpos x (seq N)) (manePotential_nonpos hA_nonpos (seq N) x)
        (aubryRel_iff.mp (hseqC N))
      have hbound := hlip x hx y (seq N)
      rw [show (manePotential T A x y).unbotD 0 = r by rw [← hr]; rfl,
        show (manePotential T A x (seq N)).unbotD 0 = 0 by rw [hxz0]; rfl, sub_zero] at hbound
      have hL_bound := mul_le_of_le_div_add_one hL_nn hδ hdist.le
      linarith [(abs_le.mp hbound).1]
    rw [← hr, le_antisymm hr_le0 hr_ge0, WithBot.coe_zero]
  have hyx0 : manePotential T A y x = 0 := by
    refine le_antisymm (manePotential_nonpos hA_nonpos y x) ?_
    refine (le_manePotential_iff_of_nonpos le_rfl).mpr ?_
    intro ε hε
    refine manePotentialEps_le_coe_of_forall_pos fun α hα ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hdist_lim (ε / 2) (half_pos hε))
    have hdist_yw : sftDist y (seq N) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (sftDist_nonneg y (seq N))] using hN N le_rfl
    obtain ⟨_, hwx0⟩ := withBot_eq_zero_of_nonpos_add_eq_zero
      (manePotential_nonpos hA_nonpos x (seq N)) (manePotential_nonpos hA_nonpos (seq N) x)
      (aubryRel_iff.mp (hseqC N))
    obtain ⟨n, z, hn1, hz_shift, hdist_wz, hsum⟩ := exists_witness_of_eq_coe hA_nonpos hwx0
      (half_pos hε) hα
    exact (WithBot.coe_le_coe.mpr (by linarith)).trans
      (birkhoffSum_le_manePotentialEps hA_nonpos hn1 hz_shift
        ((sftDist_triangle y (seq N) z).trans_lt (by linarith)))
  rw [mem_ofPred_eq, aubryRel_iff, hxy0, hyx0, add_zero]

/-- **Lemma `lem-irreclosed`** (compactness): every irreducible component of $\Omega$ is compact. -/
theorem isCompact_irreducibleComponent [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC : IsIrreducibleComponent T A C) :
    IsCompact C :=
  (isClosed_irreducibleComponent hprim hA hA_nonpos hC).isCompact

/-- If $A$ does not vanish identically, no irreducible component equals the full shift $X$. -/
lemma ne_univ_irreducibleComponent_of_exists_ne_zero {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hne : ∃ x, A x ≠ 0)
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC : IsIrreducibleComponent T A C) :
    C ≠ Set.univ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨x₀, _, rfl⟩ := hC
  intro huniv
  have hx_mem : x ∈ {y | aubryRel T A x₀ y} := huniv.symm ▸ Set.mem_univ x
  exact hx (potential_eq_zero_of_mem_aubrySet hA hA_nonpos
    (mem_aubrySet_right_of_aubryRel hA hA_nonpos hx_mem))

/-- **Lemma `lem-finitcosts3`** (nonpositivity): $S^{\mathrm{ext}}(j, i) \le 0$ for all
irreducible components $\Omega_j, \Omega_i$. -/
theorem externalCost_nonpos {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA_nonpos : ∀ x, A x ≤ 0)
    {C_j C_i : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC_i : IsIrreducibleComponent T A C_i) :
    externalCost T A C_j C_i ≤ (0 : WithBot ℝ) := by
  obtain ⟨x₀, hx₀, rfl⟩ := hC_i
  have hx₀C : x₀ ∈ {y | aubryRel T A x₀ y} := aubryRel_refl_of_mem_aubrySet hx₀
  rw [externalCost_def]
  have hiInf_le : (⨅ x ∈ {y | aubryRel T A x₀ y}, ⨆ (z : Dynamics.OneSidedMarkovSpace T)
      (_ : Dynamics.oneSidedMarkovShift T z = x) (_ : z ∉ {y | aubryRel T A x₀ y}) (y ∈ C_j),
      manePotential T A y z + (A z : WithBot ℝ)) ≤
      ⨆ (z : Dynamics.OneSidedMarkovSpace T)
        (_ : Dynamics.oneSidedMarkovShift T z = x₀) (_ : z ∉ {y | aubryRel T A x₀ y}) (y ∈ C_j),
        manePotential T A y z + (A z : WithBot ℝ) := by
    refine (ciInf_le' (fun x ↦ ⨅ (_ : x ∈ {y | aubryRel T A x₀ y}),
      ⨆ (z : Dynamics.OneSidedMarkovSpace T) (_ : Dynamics.oneSidedMarkovShift T z = x)
        (_ : z ∉ {y | aubryRel T A x₀ y}) (y ∈ C_j),
        manePotential T A y z + (A z : WithBot ℝ)) x₀).trans ?_
    rw [ciInf_pos hx₀C]
  refine hiInf_le.trans
    (ciSup_le' fun z ↦ ciSup_le' fun _ ↦ ciSup_le' fun _ ↦ ciSup_le' fun y ↦ ciSup_le' fun _ ↦ ?_)
  exact withBot_add_nonpos
    (manePotential_nonpos hA_nonpos y z) (WithBot.coe_le_coe.mpr (hA_nonpos z))

/-- **Lemma `lem-finitcosts3`** (finiteness): if every $x \in \Omega_i$ admits a $\sigma$-preimage
outside $\Omega_i$, then $S^{\mathrm{ext}}(j, i) \neq \perp$. -/
theorem externalCost_ne_bot [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0)
    {C_j C_i : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC_j : IsIrreducibleComponent T A C_j) (hC_i : IsIrreducibleComponent T A C_i)
    (hpre : ∀ x ∈ C_i, ∃ z : Dynamics.OneSidedMarkovSpace T,
      Dynamics.oneSidedMarkovShift T z = x ∧ z ∉ C_i) :
    externalCost T A C_j C_i ≠ ⊥ := by
  obtain ⟨y₀, hy₀, rfl⟩ := hC_j
  obtain ⟨x₀, hx₀, rfl⟩ := hC_i
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) := ⟨x₀⟩
  let C_j' := {y | aubryRel T A y₀ y}
  let C_i' := {y | aubryRel T A x₀ y}
  have hy₀C : y₀ ∈ C_j' := aubryRel_refl_of_mem_aubrySet hy₀
  obtain ⟨B, _, hB_low⟩ := exists_lower_bound_manePotential_of_mem_aubrySet hprim hA hA_nonpos
  let M := Dynamics.oneSidedSupNorm A
  have hlow : ((-B - M : ℝ) : WithBot ℝ) ≤ externalCost T A C_j' C_i' := by
    rw [externalCost_def]
    refine le_ciInf fun x ↦ ?_
    by_cases hx : x ∈ C_i'
    · rw [ciInf_pos hx]
      obtain ⟨z, hz_shift, hz_not⟩ := hpre x hx
      obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp
        (manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hy₀ z)
      have hr_ge : -B ≤ r := by have h := hB_low y₀ hy₀ z; rw [← hr] at h; exact h
      have hA_ge : -M ≤ A z := by
        linarith [(abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA z)).1]
      have hsum_ge : ((-B - M : ℝ) : WithBot ℝ) ≤
          manePotential T A y₀ z + (A z : WithBot ℝ) := by
        rw [← hr, ← WithBot.coe_add, WithBot.coe_le_coe]; linarith
      have hBddZ : BddAbove (Set.range fun z' : Dynamics.OneSidedMarkovSpace T ↦
          ⨆ (_ : Dynamics.oneSidedMarkovShift T z' = x) (_ : z' ∉ C_i') (y ∈ C_j'),
          manePotential T A y z' + (A z' : WithBot ℝ)) :=
        ⟨(0 : WithBot ℝ), by
          rintro _ ⟨z', rfl⟩
          exact ciSup_le' fun _ ↦ ciSup_le' fun _ ↦ ciSup_le' fun y ↦ ciSup_le' fun _ ↦
            withBot_add_nonpos (manePotential_nonpos hA_nonpos y z')
              (WithBot.coe_le_coe.mpr (hA_nonpos z'))⟩
      have hBddY : BddAbove (Set.range fun y : Dynamics.OneSidedMarkovSpace T ↦
          ⨆ (_ : y ∈ C_j'), manePotential T A y z + (A z : WithBot ℝ)) :=
        ⟨(0 : WithBot ℝ), by
          rintro _ ⟨y, rfl⟩
          exact ciSup_le' fun _ ↦ withBot_add_nonpos (manePotential_nonpos hA_nonpos y z)
            (WithBot.coe_le_coe.mpr (hA_nonpos z))⟩
      refine hsum_ge.trans ((le_ciSup hBddZ z).trans' ?_)
      rw [ciSup_pos hz_shift, ciSup_pos hz_not]
      refine (le_ciSup hBddY y₀).trans' ?_
      rw [ciSup_pos hy₀C]
    · rw [iInf, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hx h⟩, WithBot.sInf_eq (by simp) (by simp)]
      simp; linarith [Dynamics.oneSidedSupNorm_nonneg A]
  intro hbot; rw [hbot] at hlow; exact absurd hlow (by simp)

/-- **Lemma `lem-bonnesuite`**: for every $y \in \Omega$ and $x \in X$, there exist sequences
$\xi^n \to y$ and $k_n \ge 1$ with $\sigma^{k_n}(\xi^n) = x$ and
$S_{k_n}(A)(\xi^n) \to S(y, x)$. -/
theorem exists_seq_tendsto_manePotential [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0)
    {y : Dynamics.OneSidedMarkovSpace T} (hy : y ∈ aubrySet T A)
    (x : Dynamics.OneSidedMarkovSpace T) :
    ∃ (ξ : ℕ → Dynamics.OneSidedMarkovSpace T) (k : ℕ → ℕ),
      Tendsto (fun n ↦ sftDist y (ξ n)) atTop (𝓝 0) ∧
      (∀ n, 1 ≤ k n) ∧
      (∀ n, (Dynamics.oneSidedMarkovShift T)^[k n] (ξ n) = x) ∧
      Tendsto (fun n ↦ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (ξ n)) atTop
        (𝓝 ((manePotential T A y x).unbotD 0)) := by
  obtain ⟨s, hs⟩ := WithBot.ne_bot_iff_exists.mp
    (manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hy x)
  rw [show (manePotential T A y x).unbotD 0 = s by rw [← hs]; rfl]
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hr_ex : ∀ n : ℕ, ∃ r : ℝ, manePotentialEps T A (ε n) y x = (r : WithBot ℝ) ∧ s ≤ r := by
    intro n
    have hle : (s : WithBot ℝ) ≤ manePotentialEps T A (ε n) y x := by
      rw [hs]; exact manePotential_le_manePotentialEps T A (hε_pos n) y x
    have hne_n : manePotentialEps T A (ε n) y x ≠ ⊥ := by
      intro hbot; rw [hbot] at hle; exact absurd hle (by simp)
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne_n
    rw [← hr, WithBot.coe_le_coe] at hle; exact ⟨r, hr.symm, hle⟩
  let r : ℕ → ℝ := fun n ↦ (hr_ex n).choose
  have hr_eq : ∀ n, manePotentialEps T A (ε n) y x = (r n : WithBot ℝ) :=
    fun n ↦ (hr_ex n).choose_spec.1
  have hr_ge : ∀ n, s ≤ r n := fun n ↦ (hr_ex n).choose_spec.2
  have hwit : ∀ n : ℕ, ∃ (kn : ℕ) (ξn : Dynamics.OneSidedMarkovSpace T),
      1 ≤ kn ∧ (Dynamics.oneSidedMarkovShift T)^[kn] ξn = x ∧
        sftDist y ξn < ε n ∧ r n - ε n < birkhoffSum (Dynamics.oneSidedMarkovShift T) A kn ξn :=
    fun n ↦ exists_witness_of_lt_manePotentialEps hA_nonpos
      (by rw [hr_eq n, WithBot.coe_lt_coe]; linarith [hε_pos n])
  let k : ℕ → ℕ := fun n ↦ (hwit n).choose
  let ξ : ℕ → Dynamics.OneSidedMarkovSpace T := fun n ↦ (hwit n).choose_spec.choose
  have hk1 : ∀ n, 1 ≤ k n := fun n ↦ (hwit n).choose_spec.choose_spec.1
  have hξ_shift : ∀ n, (Dynamics.oneSidedMarkovShift T)^[k n] (ξ n) = x :=
    fun n ↦ (hwit n).choose_spec.choose_spec.2.1
  have hξ_dist : ∀ n, sftDist y (ξ n) < ε n :=
    fun n ↦ (hwit n).choose_spec.choose_spec.2.2.1
  have hξ_sum_gt : ∀ n, r n - ε n < birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (ξ n) :=
    fun n ↦ (hwit n).choose_spec.choose_spec.2.2.2
  have hξ_sum_le : ∀ n, birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (ξ n) ≤ r n := by
    intro n
    have hle := birkhoffSum_le_manePotentialEps hA_nonpos (hk1 n) (hξ_shift n) (hξ_dist n)
    rwa [hr_eq n, WithBot.coe_le_coe] at hle
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr_lim : Tendsto r atTop (𝓝 s) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hex : ∃ ε₀ : ℝ, 0 < ε₀ ∧ manePotentialEps T A ε₀ y x < ((s + δ : ℝ) : WithBot ℝ) := by
      rcases lt_or_ge 0 (s + δ) with hpos | hnonpos
      · exact ⟨1, zero_lt_one,
          (manePotentialEps_nonpos hA_nonpos 1 y x).trans_lt (by exact_mod_cast hpos)⟩
      · by_contra hno; push Not at hno
        have hle : ((s + δ : ℝ) : WithBot ℝ) ≤ manePotential T A y x :=
          (le_manePotential_iff_of_nonpos (WithBot.coe_le_coe.mpr hnonpos)).mpr hno
        rw [← hs, WithBot.coe_le_coe] at hle; linarith
    obtain ⟨ε₀, hε₀_pos, hε₀_lt⟩ := hex
    refine ((hε_lim.eventually (gt_mem_nhds hε₀_pos)).mono fun _ hn ↦ hn.le).mono fun n hn ↦ ?_
    have hmono : (r n : WithBot ℝ) < ((s + δ : ℝ) : WithBot ℝ) := by
      rw [← hr_eq n]; exact (manePotentialEps_mono hA_nonpos hn y x).trans_lt hε₀_lt
    have hr_lt : r n < s + δ := WithBot.coe_lt_coe.mp hmono
    rw [Real.dist_eq, abs_lt]; refine ⟨?_, ?_⟩ <;> linarith [hr_ge n]
  refine ⟨ξ, k, tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ)) tendsto_const_nhds
    hε_lim (fun n ↦ sftDist_nonneg y (ξ n)) (fun n ↦ (hξ_dist n).le), hk1, hξ_shift, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hr_lim.sub hε_lim) hr_lim
    (fun n ↦ (hξ_sum_gt n).le) hξ_sum_le

end IrreducibleComponentsAndCosts

end Papers.arxiv_2501_10932
