import Target

private lemma modeEntropy_one (α : ℝ) (hα : 0 < α) :
    BosonicGaussianRenyiViolation.modeEntropy α 1 = 0 := by
  unfold BosonicGaussianRenyiViolation.modeEntropy
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  have h2 : ((1 : ℝ) - 1) / 2 = 0 := by norm_num
  rw [h1, h2, Real.one_rpow, Real.zero_rpow (ne_of_gt hα)]
  norm_num

private lemma scalar_ineq (α : ℝ) (hα : 2 < α) :
    4 * BosonicGaussianRenyiViolation.modeEntropy α 2 -
      2 * BosonicGaussianRenyiViolation.modeEntropy α 4 < 0 := by
  unfold BosonicGaussianRenyiViolation.modeEntropy
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hnum2 : 0 < (3 : ℝ) ^ α - 1 := by
    have h1 : (1 : ℝ) < (3 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα0
    linarith
  have hnum4 : 0 < (5 : ℝ) ^ α - (3 : ℝ) ^ α := by
    have h1 : (3 : ℝ) ^ α < (5 : ℝ) ^ α := Real.rpow_lt_rpow (by norm_num) (by norm_num) hα0
    linarith
  have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have h10α : 0 < (10 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hkey : ((3 : ℝ) ^ α - 1) ^ 2 < (2 : ℝ) ^ α * ((5 : ℝ) ^ α - (3 : ℝ) ^ α) := by
    let g : ℝ → ℝ := fun t =>
      1 + 2 * (3 / 10 : ℝ) ^ t - (9 / 10 : ℝ) ^ t - (6 / 10 : ℝ) ^ t - (1 / 10 : ℝ) ^ t
    have hg_deriv : ∀ x : ℝ, HasDerivAt g
        (2 * ((3 / 10 : ℝ) ^ x * Real.log (3 / 10)) -
          (9 / 10 : ℝ) ^ x * Real.log (9 / 10) -
          (6 / 10 : ℝ) ^ x * Real.log (6 / 10) -
          (1 / 10 : ℝ) ^ x * Real.log (1 / 10)) x := by
      intro x
      have h3 : HasDerivAt (fun t => (3 / 10 : ℝ) ^ t)
          ((3 / 10 : ℝ) ^ x * Real.log (3 / 10)) x := by
        simpa [mul_comm, mul_one] using
          HasDerivAt.const_rpow (a := (3 / 10 : ℝ)) (by norm_num) (hasDerivAt_id x)
      have h9 : HasDerivAt (fun t => (9 / 10 : ℝ) ^ t)
          ((9 / 10 : ℝ) ^ x * Real.log (9 / 10)) x := by
        simpa [mul_comm, mul_one] using
          HasDerivAt.const_rpow (a := (9 / 10 : ℝ)) (by norm_num) (hasDerivAt_id x)
      have h6 : HasDerivAt (fun t => (6 / 10 : ℝ) ^ t)
          ((6 / 10 : ℝ) ^ x * Real.log (6 / 10)) x := by
        simpa [mul_comm, mul_one] using
          HasDerivAt.const_rpow (a := (6 / 10 : ℝ)) (by norm_num) (hasDerivAt_id x)
      have h1 : HasDerivAt (fun t => (1 / 10 : ℝ) ^ t)
          ((1 / 10 : ℝ) ^ x * Real.log (1 / 10)) x := by
        simpa [mul_comm, mul_one] using
          HasDerivAt.const_rpow (a := (1 / 10 : ℝ)) (by norm_num) (hasDerivAt_id x)
      have hall := ((((hasDerivAt_const x (1 : ℝ)).add (h3.const_mul 2)).sub h9).sub h6).sub h1
      convert hall using 1
      ring
    have hg_pos_deriv : ∀ x ∈ Set.Ioi (2 : ℝ), 0 < deriv g x := by
      intro x hx
      rw [(hg_deriv x).deriv]
      have hx2 : (2 : ℝ) < x := hx
      have h3pos : 0 < (3 / 10 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
      have h1pos : 0 < (1 / 10 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
      have hlog1 : Real.log (1 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hlog9 : Real.log (9 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hlog6 : Real.log (6 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hr9 : (9 : ℝ) * (3 / 10 : ℝ) ^ x < (9 / 10 : ℝ) ^ x := by
        have h3x : (3 : ℝ) ^ (2 : ℝ) < (3 : ℝ) ^ x := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hx2
        have hdiv : (9 / 10 : ℝ) ^ x = (3 : ℝ) ^ x * (3 / 10 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
        rw [hdiv]
        have h9eq : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h9eq]
        exact mul_lt_mul_of_pos_right h3x h3pos
      have hr6 : (4 : ℝ) * (3 / 10 : ℝ) ^ x < (6 / 10 : ℝ) ^ x := by
        have h2x : (2 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ x := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hx2
        have hdiv : (6 / 10 : ℝ) ^ x = (2 : ℝ) ^ x * (3 / 10 : ℝ) ^ x := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
        rw [hdiv]
        have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4eq]
        exact mul_lt_mul_of_pos_right h2x h3pos
      have hc : 0 < 2 * Real.log (3 / 10 : ℝ) - 9 * Real.log (9 / 10 : ℝ) - 4 * Real.log (6 / 10 : ℝ) := by
        have hl : Real.log ((3 / 10 : ℝ) ^ (2 : ℕ) / ((9 / 10 : ℝ) ^ (9 : ℕ) * (6 / 10 : ℝ) ^ (4 : ℕ))) =
            2 * Real.log (3 / 10 : ℝ) - 9 * Real.log (9 / 10 : ℝ) - 4 * Real.log (6 / 10 : ℝ) := by
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow]
          push_cast
          ring
        rw [← hl]
        apply Real.log_pos
        norm_num
      have hterm1 : 0 < -((1 / 10 : ℝ) ^ x * Real.log (1 / 10)) := by nlinarith
      have hterm9 : -(9 * (3 / 10 : ℝ) ^ x * Real.log (9 / 10)) < -((9 / 10 : ℝ) ^ x * Real.log (9 / 10)) := by
        nlinarith
      have hterm6 : -(4 * (3 / 10 : ℝ) ^ x * Real.log (6 / 10)) < -((6 / 10 : ℝ) ^ x * Real.log (6 / 10)) := by
        nlinarith
      have hbase : 0 < (3 / 10 : ℝ) ^ x *
          (2 * Real.log (3 / 10 : ℝ) - 9 * Real.log (9 / 10 : ℝ) - 4 * Real.log (6 / 10 : ℝ)) :=
        mul_pos h3pos hc
      linarith
    have hg_mono : StrictMonoOn g (Set.Ici 2) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 2)
      · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact hg_pos_deriv x hx
    have hg2 : g 2 = 0 := by
      simp only [g]
      norm_num
    have hgα : 0 < g α := by
      rw [← hg2]
      exact hg_mono (Set.mem_Ici.mpr (le_refl 2)) (Set.mem_Ici.mpr (le_of_lt hα)) hα
    have hmul : g α * (10 : ℝ) ^ α = (2 : ℝ) ^ α * ((5 : ℝ) ^ α - (3 : ℝ) ^ α) - ((3 : ℝ) ^ α - 1) ^ 2 := by
      have h9 : (9 / 10 : ℝ) ^ α * (10 : ℝ) ^ α = (3 : ℝ) ^ α * (3 : ℝ) ^ α := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        have h93 : (9 / 10 : ℝ) * 10 = 3 * 3 := by norm_num
        rw [h93, Real.mul_rpow (by norm_num) (by norm_num)]
      have h6 : (6 / 10 : ℝ) ^ α * (10 : ℝ) ^ α = (2 : ℝ) ^ α * (3 : ℝ) ^ α := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        have h62 : (6 / 10 : ℝ) * 10 = 2 * 3 := by norm_num
        rw [h62, Real.mul_rpow (by norm_num) (by norm_num)]
      have h3 : (3 / 10 : ℝ) ^ α * (10 : ℝ) ^ α = (3 : ℝ) ^ α := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have h1 : (1 / 10 : ℝ) ^ α * (10 : ℝ) ^ α = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have h10 : (10 : ℝ) ^ α = (2 : ℝ) ^ α * (5 : ℝ) ^ α := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      dsimp only [g]
      calc (1 + 2 * (3 / 10 : ℝ) ^ α - (9 / 10 : ℝ) ^ α - (6 / 10 : ℝ) ^ α - (1 / 10 : ℝ) ^ α) * (10 : ℝ) ^ α
        _ = (10 : ℝ) ^ α + 2 * ((3 / 10 : ℝ) ^ α * (10 : ℝ) ^ α) -
            (9 / 10 : ℝ) ^ α * (10 : ℝ) ^ α - (6 / 10 : ℝ) ^ α * (10 : ℝ) ^ α -
            (1 / 10 : ℝ) ^ α * (10 : ℝ) ^ α := by ring
        _ = (2 : ℝ) ^ α * (5 : ℝ) ^ α + 2 * (3 : ℝ) ^ α -
            (3 : ℝ) ^ α * (3 : ℝ) ^ α - (2 : ℝ) ^ α * (3 : ℝ) ^ α - 1 := by
          rw [h3, h9, h6, h1, h10]
        _ = (2 : ℝ) ^ α * ((5 : ℝ) ^ α - (3 : ℝ) ^ α) - ((3 : ℝ) ^ α - 1) ^ 2 := by ring
    have hpos : 0 < g α * (10 : ℝ) ^ α := mul_pos hgα h10α
    linarith
  have hlog : Real.log (((3 : ℝ) ^ α - 1) ^ (2 : ℕ)) < Real.log ((2 : ℝ) ^ α * ((5 : ℝ) ^ α - (3 : ℝ) ^ α)) :=
    Real.log_lt_log (sq_pos_of_pos hnum2) hkey
  have hl1 : Real.log (((3 : ℝ) ^ α - 1) ^ (2 : ℕ)) = 2 * Real.log ((3 : ℝ) ^ α - 1) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hl2 : Real.log ((2 : ℝ) ^ α * ((5 : ℝ) ^ α - (3 : ℝ) ^ α)) =
      Real.log ((2 : ℝ) ^ α) + Real.log ((5 : ℝ) ^ α - (3 : ℝ) ^ α) :=
    Real.log_mul (ne_of_gt h2α) (ne_of_gt hnum4)
  have hneg : 2 * (2 * Real.log ((3 : ℝ) ^ α - 1) -
      (Real.log ((2 : ℝ) ^ α) + Real.log ((5 : ℝ) ^ α - (3 : ℝ) ^ α))) < 0 := by
    linarith
  have hdivneg : 2 * (2 * Real.log ((3 : ℝ) ^ α - 1) -
      (Real.log ((2 : ℝ) ^ α) + Real.log ((5 : ℝ) ^ α - (3 : ℝ) ^ α))) / (α - 1) < 0 :=
    div_neg_of_neg_of_pos hneg hα1
  have h2eq : (((2 : ℝ) + 1) / 2) ^ α - (((2 : ℝ) - 1) / 2) ^ α = ((3 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
    have h2p1 : (2 : ℝ) + 1 = 3 := by norm_num
    have h2m1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h2p1, h2m1, Real.one_rpow]
    ring
  have h4eq : (((4 : ℝ) + 1) / 2) ^ α - (((4 : ℝ) - 1) / 2) ^ α = ((5 : ℝ) ^ α - (3 : ℝ) ^ α) / (2 : ℝ) ^ α := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
    have h4p1 : (4 : ℝ) + 1 = 5 := by norm_num
    have h4m1 : (4 : ℝ) - 1 = 3 := by norm_num
    rw [h4p1, h4m1]
    ring
  rw [h2eq, h4eq, Real.log_div (ne_of_gt hnum2) (ne_of_gt h2α),
    Real.log_div (ne_of_gt hnum4) (ne_of_gt h2α)]
  have hgoal_eq :
      4 * ((Real.log ((3 : ℝ) ^ α - 1) - Real.log ((2 : ℝ) ^ α)) / (α - 1)) -
        2 * ((Real.log ((5 : ℝ) ^ α - (3 : ℝ) ^ α) - Real.log ((2 : ℝ) ^ α)) / (α - 1)) =
      2 * (2 * Real.log ((3 : ℝ) ^ α - 1) -
        (Real.log ((2 : ℝ) ^ α) + Real.log ((5 : ℝ) ^ α - (3 : ℝ) ^ α))) / (α - 1) := by
    ring
  rw [hgoal_eq]
  exact hdivneg

private lemma roots_prod_X_sub_C_finset {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (f j))).roots =
      Multiset.map f Finset.univ.val := by
  have h : Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (f j)) =
      (Multiset.map (fun x => Polynomial.X - Polynomial.C x) (Multiset.map f Finset.univ.val)).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

private lemma entropy_eq_of_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (V Ω : Matrix ι ι ℝ)
    (hVpsd : @Matrix.PosSemidef ι ℂ _ Complex.partialOrder _ (V.map Complex.ofReal))
    (hΩ : Ω.transpose = -Ω)
    (μ : ι → ℝ)
    (hchar : ((Complex.I • Ω.map Complex.ofReal) * V.map Complex.ofReal).charpoly =
      Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (μ j : ℂ))) :
    BosonicGaussianRenyiViolation.entropy α V Ω =
      (1 / 2 : ℝ) * Finset.sum Finset.univ (fun j => BosonicGaussianRenyiViolation.modeEntropy α |μ j|) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  let _ : PartialOrder (Matrix ι ι ℂ) := Matrix.instPartialOrder
  let _ : StarOrderedRing (Matrix ι ι ℂ) := Matrix.instStarOrderedRing
  let _ : NonnegSpectrumClass ℝ (Matrix ι ι ℂ) := Matrix.instNonnegSpectrumClass
  let R : Matrix ι ι ℂ := CFC.sqrt (V.map Complex.ofReal)
  let M : Matrix ι ι ℂ := R * (Complex.I • Ω.map Complex.ofReal) * R
  have hVnn : (0 : Matrix ι ι ℂ) ≤ V.map Complex.ofReal := Matrix.PosSemidef.nonneg hVpsd
  have hRnn : (0 : Matrix ι ι ℂ) ≤ R := CFC.sqrt_nonneg (V.map Complex.ofReal)
  have hRsa : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hRnn).isHermitian
  have hIΩ : (Complex.I • Ω.map Complex.ofReal).IsHermitian := by
    ext i j
    have hji : Ω j i = -Ω i j := congrFun (congrFun hΩ i) j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_I, hji, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
    ring
  have hM : M.IsHermitian := by
    show (R * (Complex.I • Ω.map Complex.ofReal) * R).conjTranspose =
      R * (Complex.I • Ω.map Complex.ofReal) * R
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRsa.eq, hIΩ.eq, Matrix.mul_assoc]
  have hR2 : R * R = V.map Complex.ofReal := CFC.sqrt_mul_sqrt_self (V.map Complex.ofReal) hVnn
  have hcharM : M.charpoly = ((Complex.I • Ω.map Complex.ofReal) * V.map Complex.ofReal).charpoly := by
    calc M.charpoly
      _ = (R * ((Complex.I • Ω.map Complex.ofReal) * R)).charpoly := by simp [M, Matrix.mul_assoc]
      _ = (((Complex.I • Ω.map Complex.ofReal) * R) * R).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((Complex.I • Ω.map Complex.ofReal) * (R * R)).charpoly := by simp [Matrix.mul_assoc]
      _ = ((Complex.I • Ω.map Complex.ofReal) * V.map Complex.ofReal).charpoly := by rw [hR2]
  have hchar_ev : M.charpoly =
      Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C ((hM.eigenvalues j : ℝ) : ℂ)) :=
    hM.charpoly_eq
  have hprod_eq : Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C ((hM.eigenvalues j : ℝ) : ℂ)) =
      Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (μ j : ℂ)) := by
    rw [← hchar_ev, hcharM, hchar]
  have hroots : Multiset.map (fun j => ((hM.eigenvalues j : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun j => (μ j : ℂ)) Finset.univ.val := by
    have h1 := congrArg Polynomial.roots hprod_eq
    rw [roots_prod_X_sub_C_finset, roots_prod_X_sub_C_finset] at h1
    exact h1
  have hroots_real : Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map μ Finset.univ.val := by
    have hinj : Function.Injective (Complex.ofReal : ℝ → ℂ) := Complex.ofReal_injective
    have hmap : Multiset.map Complex.ofReal (Multiset.map hM.eigenvalues Finset.univ.val) =
        Multiset.map Complex.ofReal (Multiset.map μ Finset.univ.val) := by
      simpa [Multiset.map_map] using hroots
    exact Multiset.map_injective hinj hmap
  have hsum : Finset.sum Finset.univ (fun j => BosonicGaussianRenyiViolation.modeEntropy α |hM.eigenvalues j|) =
      Finset.sum Finset.univ (fun j => BosonicGaussianRenyiViolation.modeEntropy α |μ j|) := by
    have hm := congrArg (Multiset.map (fun x : ℝ => BosonicGaussianRenyiViolation.modeEntropy α |x|)) hroots_real
    have hs := congrArg Multiset.sum hm
    rw [Multiset.map_map, Multiset.map_map] at hs
    exact hs
  unfold BosonicGaussianRenyiViolation.entropy
  dsimp only
  split_ifs with h
  · exact congrArg ((1 / 2 : ℝ) * ·) hsum
  · exact absurd hM h

private lemma det_block_antidiag_mul {m : ℕ} (Q P : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (Polynomial ℂ)) 0
        ((-(Complex.I • Q)).map Polynomial.C) (Matrix.scalar (Fin m) Polynomial.X) *
      Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X)
        ((-(Complex.I • P)).map Polynomial.C)
        ((Complex.I • Q).map Polynomial.C)
        (Matrix.scalar (Fin m) Polynomial.X) =
      Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X)
        ((-(Complex.I • P)).map Polynomial.C)
        0
        (Matrix.scalar (Fin m) (Polynomial.X ^ 2) - (Q * P).map Polynomial.C) := by
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · ext i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    have hsum : Finset.sum Finset.univ (fun k : Fin m =>
        Polynomial.C (-(Complex.I * Q i k)) * Polynomial.C (-(Complex.I * P k j))) =
        -Polynomial.C (Finset.sum Finset.univ (fun k : Fin m => Q i k * P k j)) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← map_mul, ← map_neg]
      congr 1
      calc -(Complex.I * Q i k) * -(Complex.I * P k j)
        _ = (Complex.I * Complex.I) * (Q i k * P k j) := by ring
        _ = -(Q i k * P k j) := by rw [Complex.I_mul_I]; ring
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp [sq]; ring
    · simp [hij]

private lemma det_block_antidiag {m : ℕ} (Q P : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X)
        ((-(Complex.I • P)).map Polynomial.C)
        ((Complex.I • Q).map Polynomial.C)
        (Matrix.scalar (Fin m) Polynomial.X)).det =
    (Matrix.scalar (Fin m) (Polynomial.X ^ 2) - (Q * P).map Polynomial.C).det := by
  have hdetX : (Matrix.scalar (Fin m) (Polynomial.X : Polynomial ℂ)).det = Polynomial.X ^ m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdetL : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (Polynomial ℂ)) 0
      ((-(Complex.I • Q)).map Polynomial.C) (Matrix.scalar (Fin m) Polynomial.X)).det = Polynomial.X ^ m := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hdetX]
  have hdetLA : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (Polynomial ℂ)) 0
      ((-(Complex.I • Q)).map Polynomial.C) (Matrix.scalar (Fin m) Polynomial.X) *
    Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X)
      ((-(Complex.I • P)).map Polynomial.C)
      ((Complex.I • Q).map Polynomial.C)
      (Matrix.scalar (Fin m) Polynomial.X)).det =
      Polynomial.X ^ m * (Matrix.scalar (Fin m) (Polynomial.X ^ 2) - (Q * P).map Polynomial.C).det := by
    rw [det_block_antidiag_mul, Matrix.det_fromBlocks_zero₂₁, hdetX]
  have hXne : (Polynomial.X : Polynomial ℂ) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  rw [Matrix.det_mul, hdetL] at hdetLA
  exact (mul_right_inj' hXne).mp hdetLA

private noncomputable def witnessQ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, 2 * Real.sqrt 3, 3;
     2 * Real.sqrt 3, 4, 2 * Real.sqrt 3;
     3, 2 * Real.sqrt 3, 4]

private noncomputable def witnessP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, -(2 * Real.sqrt 3), 3;
     -(2 * Real.sqrt 3), 4, -(2 * Real.sqrt 3);
     3, -(2 * Real.sqrt 3), 4]

private noncomputable def witnessV : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p.2 = 0 ∧ q.2 = 0 then witnessQ p.1 q.1
    else if p.2 = 1 ∧ q.2 = 1 then witnessP p.1 q.1
    else 0

private noncomputable def witnessB : Matrix (Fin 4) (Fin 3 × Fin 2) ℂ :=
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  Matrix.of fun r p =>
    match r.val, p.1.val, p.2.val with
    | 0, 0, 0 => 2
    | 0, 1, 0 => s3
    | 0, 2, 0 => 3 / 2
    | 0, 0, 1 => -Complex.I / 2
    | 0, 1, 1 => 0
    | 0, 2, 1 => 0
    | 1, 0, 0 => 0
    | 1, 1, 0 => 1
    | 1, 2, 0 => s3 / 2
    | 1, 0, 1 => Complex.I * s3 / 2
    | 1, 1, 1 => -Complex.I
    | 1, 2, 1 => 0
    | 2, 0, 0 => 0
    | 2, 1, 0 => 0
    | 2, 2, 0 => 1
    | 2, 0, 1 => 0
    | 2, 1, 1 => Complex.I * s3 / 2
    | 2, 2, 1 => -Complex.I
    | 3, 0, 1 => s3
    | 3, 1, 1 => -(3 / 2)
    | 3, 2, 1 => s3
    | _, _, _ => 0

private lemma hs3_c : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma hs3_c_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by rw [sq, hs3_c]

private lemma witnessB_mul_00 (i j : Fin 3) :
    (witnessB.conjTranspose * witnessB) (i, 0) (j, 0) =
      (witnessV.map Complex.ofReal -
        Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal) (i, 0) (j, 0) := by
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_four, witnessB, witnessV, witnessQ, witnessP,
       BosonicGaussianRenyiViolation.symplecticForm, map_ofNat]
     first | done | (ring_nf; first | done | (simp [hs3_c_sq]; try ring)))

private lemma witnessB_mul_01 (i j : Fin 3) :
    (witnessB.conjTranspose * witnessB) (i, 0) (j, 1) =
      (witnessV.map Complex.ofReal -
        Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal) (i, 0) (j, 1) := by
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_four, witnessB, witnessV, witnessQ, witnessP,
       BosonicGaussianRenyiViolation.symplecticForm, map_ofNat]
     first | done | (ring_nf; first | done | (simp [hs3_c_sq]; try ring)))

private lemma witnessB_mul_10 (i j : Fin 3) :
    (witnessB.conjTranspose * witnessB) (i, 1) (j, 0) =
      (witnessV.map Complex.ofReal -
        Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal) (i, 1) (j, 0) := by
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_four, witnessB, witnessV, witnessQ, witnessP,
       BosonicGaussianRenyiViolation.symplecticForm, map_ofNat]
     first | done | (ring_nf; first | done | (simp [hs3_c_sq]; try ring)))

private lemma witnessB_mul_11 (i j : Fin 3) :
    (witnessB.conjTranspose * witnessB) (i, 1) (j, 1) =
      (witnessV.map Complex.ofReal -
        Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal) (i, 1) (j, 1) := by
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_four, witnessB, witnessV, witnessQ, witnessP,
       BosonicGaussianRenyiViolation.symplecticForm, map_ofNat]
     first | done | (ring_nf; simp [Complex.I_sq, hs3_c_sq]; try ring))

private lemma witnessB_mul :
    witnessB.conjTranspose * witnessB =
      witnessV.map Complex.ofReal -
        Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b
  · exact witnessB_mul_00 i j
  · exact witnessB_mul_01 i j
  · exact witnessB_mul_10 i j
  · exact witnessB_mul_11 i j

private lemma witnessV_symm : witnessV.transpose = witnessV := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [witnessV, witnessQ, witnessP]

private lemma witness_physical :
    BosonicGaussianRenyiViolation.physicalCovariance witnessV := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  refine ⟨witnessV_symm, ?_⟩
  rw [← witnessB_mul]
  exact Matrix.posSemidef_conjTranspose_mul_self witnessB

private lemma witnessV_psd :
    @Matrix.PosSemidef (Fin 3 × Fin 2) ℂ _ Complex.partialOrder _ (witnessV.map Complex.ofReal) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  have hH : (witnessV.map Complex.ofReal -
      Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal).PosSemidef :=
    witness_physical.2
  have hHT : (witnessV.map Complex.ofReal -
      Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal).transpose.PosSemidef :=
    hH.transpose
  have hsum := (hH.add hHT).smul (a := (1 / 2 : ℝ)) (by norm_num)
  have heq : (1 / 2 : ℝ) •
      ((witnessV.map Complex.ofReal -
          Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal) +
        (witnessV.map Complex.ofReal -
          Complex.I • (BosonicGaussianRenyiViolation.symplecticForm 3).map Complex.ofReal).transpose) =
      witnessV.map Complex.ofReal := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hv : witnessV (j, b) (i, a) = witnessV (i, a) (j, b) :=
      congrFun (congrFun witnessV_symm (i, a)) (j, b)
    have hω : BosonicGaussianRenyiViolation.symplecticForm 3 (j, b) (i, a) =
        -BosonicGaussianRenyiViolation.symplecticForm 3 (i, a) (j, b) := by
      unfold BosonicGaussianRenyiViolation.symplecticForm
      by_cases hij : i = j
      · subst hij; fin_cases a <;> fin_cases b <;> simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.map_apply, smul_eq_mul, Complex.real_smul, hv, hω, Complex.ofReal_neg]
    push_cast
    ring
  rwa [heq] at hsum

private lemma restrict_skew (X : Finset (Fin 3)) :
    (BosonicGaussianRenyiViolation.restrictModes
      (BosonicGaussianRenyiViolation.symplecticForm 3) X).transpose =
    -BosonicGaussianRenyiViolation.restrictModes
      (BosonicGaussianRenyiViolation.symplecticForm 3) X := by
  ext ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, BosonicGaussianRenyiViolation.restrictModes,
    Matrix.submatrix_apply, BosonicGaussianRenyiViolation.symplecticForm]
  by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;> simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

private lemma block_charpoly_eq {m : ℕ}
    (Q P : Matrix (Fin m) (Fin m) ℝ)
    (X : Finset (Fin 3))
    (e : {p : Fin 3 × Fin 2 // p.1 ∈ X} ≃ Fin m × Fin 2)
    (hV : ∀ u v, BosonicGaussianRenyiViolation.restrictModes witnessV X u v =
      if (e u).2 = 0 ∧ (e v).2 = 0 then Q (e u).1 (e v).1
      else if (e u).2 = 1 ∧ (e v).2 = 1 then P (e u).1 (e v).1
      else 0)
    (hω : ∀ u v, BosonicGaussianRenyiViolation.restrictModes
        (BosonicGaussianRenyiViolation.symplecticForm 3) X u v =
      BosonicGaussianRenyiViolation.symplecticForm m (e u) (e v)) :
    ((Complex.I • (BosonicGaussianRenyiViolation.restrictModes
        (BosonicGaussianRenyiViolation.symplecticForm 3) X).map Complex.ofReal) *
      (BosonicGaussianRenyiViolation.restrictModes witnessV X).map Complex.ofReal).charpoly =
    (Matrix.scalar (Fin m) (Polynomial.X ^ 2) -
      ((Q * P).map Complex.ofReal).map Polynomial.C).det := by
  let eSum : Fin m × Fin 2 ≃ Fin m ⊕ Fin m :=
    { toFun := fun x => if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1
      invFun := fun s => match s with | Sum.inl i => (i, 0) | Sum.inr i => (i, 1)
      left_inv := fun ⟨i, a⟩ => by fin_cases a <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  let eTot : {p : Fin 3 × Fin 2 // p.1 ∈ X} ≃ Fin m ⊕ Fin m := e.trans eSum
  rw [← Matrix.charpoly_reindex eTot]
  have hre : Matrix.reindex eTot eTot
      ((Complex.I • (BosonicGaussianRenyiViolation.restrictModes
          (BosonicGaussianRenyiViolation.symplecticForm 3) X).map Complex.ofReal) *
        (BosonicGaussianRenyiViolation.restrictModes witnessV X).map Complex.ofReal) =
      Matrix.fromBlocks 0 (Complex.I • P.map Complex.ofReal)
        (-(Complex.I • Q.map Complex.ofReal)) 0 := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [← e.symm.sum_comp]
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro k _
        rw [hω, hV]
        have heu : e (eTot.symm (Sum.inl i)) = (i, 0) := by simp [eTot, eSum]
        have hev : e (eTot.symm (Sum.inl j)) = (j, 0) := by simp [eTot, eSum]
        rw [heu, hev, Equiv.apply_symm_apply]
        rcases k with ⟨r, c⟩
        fin_cases c <;> simp [BosonicGaussianRenyiViolation.symplecticForm]
      | inr j =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        have heu : e (eTot.symm (Sum.inl i)) = (i, 0) := by simp [eTot, eSum]
        have hev : e (eTot.symm (Sum.inr j)) = (j, 1) := by simp [eTot, eSum]
        rw [Finset.sum_eq_single (i, (1 : Fin 2))]
        · rw [hω, hV, heu, hev, Equiv.apply_symm_apply]
          simp [BosonicGaussianRenyiViolation.symplecticForm]
        · intro ⟨r, c⟩ _ hne
          rw [hω, hV, heu, hev, Equiv.apply_symm_apply]
          fin_cases c
          · simp [BosonicGaussianRenyiViolation.symplecticForm]
          · have hri : i ≠ r := fun h => hne (by subst h; rfl)
            simp [BosonicGaussianRenyiViolation.symplecticForm, hri]
        · intro h; exact absurd (Finset.mem_univ _) h
    | inr i =>
      cases v with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul]
        have heu : e (eTot.symm (Sum.inr i)) = (i, 1) := by simp [eTot, eSum]
        have hev : e (eTot.symm (Sum.inl j)) = (j, 0) := by simp [eTot, eSum]
        rw [Finset.sum_eq_single (i, (0 : Fin 2))]
        · rw [hω, hV, heu, hev, Equiv.apply_symm_apply]
          simp [BosonicGaussianRenyiViolation.symplecticForm]
        · intro ⟨r, c⟩ _ hne
          rw [hω, hV, heu, hev, Equiv.apply_symm_apply]
          fin_cases c
          · have hri : i ≠ r := fun h => hne (by subst h; rfl)
            simp [BosonicGaussianRenyiViolation.symplecticForm, hri]
          · simp [BosonicGaussianRenyiViolation.symplecticForm]
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr j =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro k _
        rw [hω, hV]
        have heu : e (eTot.symm (Sum.inr i)) = (i, 1) := by simp [eTot, eSum]
        have hev : e (eTot.symm (Sum.inr j)) = (j, 1) := by simp [eTot, eSum]
        rw [heu, hev, Equiv.apply_symm_apply]
        rcases k with ⟨r, c⟩
        fin_cases c <;> simp [BosonicGaussianRenyiViolation.symplecticForm]
  rw [hre, Matrix.charpoly, Matrix.charmatrix]
  have hsub : Matrix.scalar (Fin m ⊕ Fin m) Polynomial.X -
      Polynomial.C.mapMatrix
        (Matrix.fromBlocks 0 (Complex.I • P.map Complex.ofReal)
          (-(Complex.I • Q.map Complex.ofReal)) 0) =
      Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X)
        ((-(Complex.I • P.map Complex.ofReal)).map Polynomial.C)
        ((Complex.I • Q.map Complex.ofReal).map Polynomial.C)
        (Matrix.scalar (Fin m) Polynomial.X) := by
    ext u v
    cases u <;> cases v <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hsub, det_block_antidiag]
  congr 2
  ext i j
  simp [Matrix.mul_apply]

private def eB : {p : Fin 3 × Fin 2 // p.1 ∈ ({1} : Finset (Fin 3))} ≃ Fin 1 × Fin 2 where
  toFun p := (0, p.1.2)
  invFun x := ⟨(1, x.2), by simp⟩
  left_inv := fun ⟨⟨i, a⟩, hi⟩ => by
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    subst hi1; rfl
  right_inv := fun ⟨i, a⟩ => by fin_cases i; rfl

private lemma eB_apply (i : Fin 3) (a : Fin 2) (h : i ∈ ({1} : Finset (Fin 3))) :
    eB ⟨(i, a), h⟩ = (0, a) := rfl

private lemma entropy_B (α : ℝ) :
    BosonicGaussianRenyiViolation.entropy α
      (BosonicGaussianRenyiViolation.restrictModes witnessV ({1} : Finset (Fin 3)))
      (BosonicGaussianRenyiViolation.restrictModes
        (BosonicGaussianRenyiViolation.symplecticForm 3) ({1} : Finset (Fin 3))) =
    BosonicGaussianRenyiViolation.modeEntropy α 4 := by
  have hchar := block_charpoly_eq (!![(4 : ℝ)]) (!![(4 : ℝ)]) ({1} : Finset (Fin 3)) eB
    (fun ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩ => by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      have hj1 : j = 1 := Finset.mem_singleton.mp hj
      subst hi1; subst hj1
      fin_cases a <;> fin_cases b <;>
        simp [eB_apply, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP])
    (fun ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩ => by
      have hi1 : i = 1 := Finset.mem_singleton.mp hi
      have hj1 : j = 1 := Finset.mem_singleton.mp hj
      subst hi1; subst hj1
      fin_cases a <;> fin_cases b <;>
        simp [eB_apply, BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm])
  let μB : {p : Fin 3 × Fin 2 // p.1 ∈ ({1} : Finset (Fin 3))} → ℝ :=
    fun p => if p.1.2 = 0 then 4 else -4
  have hchar' : ((Complex.I • (BosonicGaussianRenyiViolation.restrictModes
      (BosonicGaussianRenyiViolation.symplecticForm 3) ({1} : Finset (Fin 3))).map Complex.ofReal) *
    (BosonicGaussianRenyiViolation.restrictModes witnessV ({1} : Finset (Fin 3))).map Complex.ofReal).charpoly =
    Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (μB j : ℂ)) := by
    rw [hchar, Matrix.det_fin_one, ← eB.symm.prod_comp]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Fintype.prod_prod_type, Fin.prod_univ_one,
      Fin.prod_univ_two, eB, μB, Equiv.coe_fn_symm_mk, ite_true, ite_false, one_ne_zero,
      Complex.ofReal_ofNat, Complex.ofReal_neg, map_neg, map_ofNat]
    simp [Polynomial.C_ofNat]
    ring
  let _ : PartialOrder ℂ := Complex.partialOrder
  have hpsd : ((BosonicGaussianRenyiViolation.restrictModes witnessV ({1} : Finset (Fin 3))).map Complex.ofReal).PosSemidef :=
    witnessV_psd.submatrix _
  rw [entropy_eq_of_charpoly α _ _ hpsd (restrict_skew _) μB hchar',
    ← eB.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, eB, μB,
    Equiv.coe_fn_symm_mk, ite_true, ite_false, one_ne_zero, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

private noncomputable def Q2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4, 2 * Real.sqrt 3; 2 * Real.sqrt 3, 4]

private noncomputable def P2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4, -(2 * Real.sqrt 3); -(2 * Real.sqrt 3), 4]

private lemma Q2_mul_P2 : Q2 * P2 = !![4, 0; 0, 4] := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Q2, P2, Matrix.mul_apply, Fin.sum_univ_two]; nlinarith [hs3])

private def eAB : {p : Fin 3 × Fin 2 // p.1 ∈ (({0} : Finset (Fin 3)) ∪ {1})} ≃ Fin 2 × Fin 2 where
  toFun p := (if p.1.1 = 0 then 0 else 1, p.1.2)
  invFun x := ⟨(if x.1 = 0 then 0 else 1, x.2), by
    rcases x with ⟨k, a⟩
    fin_cases k <;> simp⟩
  left_inv := fun ⟨⟨i, a⟩, hi⟩ => by
    fin_cases i
    · rfl
    · rfl
    · simp at hi
  right_inv := fun ⟨i, a⟩ => by fin_cases i <;> rfl

private lemma entropy_AB (α : ℝ) :
    BosonicGaussianRenyiViolation.entropy α
      (BosonicGaussianRenyiViolation.restrictModes witnessV (({0} : Finset (Fin 3)) ∪ {1}))
      (BosonicGaussianRenyiViolation.restrictModes
        (BosonicGaussianRenyiViolation.symplecticForm 3) (({0} : Finset (Fin 3)) ∪ {1})) =
    2 * BosonicGaussianRenyiViolation.modeEntropy α 2 := by
  have hchar := block_charpoly_eq Q2 P2 (({0} : Finset (Fin 3)) ∪ {1}) eAB
    (fun u v => by
      rcases u with ⟨⟨i, a⟩, hi⟩
      rcases v with ⟨⟨j, b⟩, hj⟩
      change BosonicGaussianRenyiViolation.restrictModes witnessV _ ⟨(i, a), hi⟩ ⟨(j, b), hj⟩ =
        if a = 0 ∧ b = 0 then Q2 (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)
        else if a = 1 ∧ b = 1 then P2 (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)
        else 0
      fin_cases i
      · fin_cases j
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP]
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP]
        · simp at hj
      · fin_cases j
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP]
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP]
        · simp at hj
      · simp at hi)
    (fun u v => by
      rcases u with ⟨⟨i, a⟩, hi⟩
      rcases v with ⟨⟨j, b⟩, hj⟩
      change BosonicGaussianRenyiViolation.restrictModes
          (BosonicGaussianRenyiViolation.symplecticForm 3) _ ⟨(i, a), hi⟩ ⟨(j, b), hj⟩ =
        BosonicGaussianRenyiViolation.symplecticForm 2 (if i = 0 then 0 else 1, a) (if j = 0 then 0 else 1, b)
      fin_cases i
      · fin_cases j
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm]
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm]
        · simp at hj
      · fin_cases j
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm]
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm]
        · simp at hj
      · simp at hi)
  let μAB : {p : Fin 3 × Fin 2 // p.1 ∈ (({0} : Finset (Fin 3)) ∪ {1})} → ℝ :=
    fun p => if p.1.2 = 0 then 2 else -2
  have hchar' : ((Complex.I • (BosonicGaussianRenyiViolation.restrictModes
      (BosonicGaussianRenyiViolation.symplecticForm 3) (({0} : Finset (Fin 3)) ∪ {1})).map Complex.ofReal) *
    (BosonicGaussianRenyiViolation.restrictModes witnessV (({0} : Finset (Fin 3)) ∪ {1})).map Complex.ofReal).charpoly =
    Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (μAB j : ℂ)) := by
    rw [hchar, Q2_mul_P2, Matrix.det_fin_two, ← eAB.symm.prod_comp]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.prod_prod_type, Fin.prod_univ_two, eAB, μAB,
      Equiv.coe_fn_symm_mk, ite_true, ite_false, one_ne_zero, zero_ne_one,
      Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_neg,
      map_zero, map_neg, map_ofNat]
    ring
  let _ : PartialOrder ℂ := Complex.partialOrder
  have hpsd : ((BosonicGaussianRenyiViolation.restrictModes witnessV (({0} : Finset (Fin 3)) ∪ {1})).map Complex.ofReal).PosSemidef :=
    witnessV_psd.submatrix _
  rw [entropy_eq_of_charpoly α _ _ hpsd (restrict_skew _) μAB hchar',
    ← eAB.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eAB, μAB,
    Equiv.coe_fn_symm_mk, ite_true, ite_false, one_ne_zero, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private def eBC : {p : Fin 3 × Fin 2 // p.1 ∈ (({1} : Finset (Fin 3)) ∪ {2})} ≃ Fin 2 × Fin 2 where
  toFun p := (if p.1.1 = 1 then 0 else 1, p.1.2)
  invFun x := ⟨(if x.1 = 0 then 1 else 2, x.2), by
    rcases x with ⟨k, a⟩
    fin_cases k <;> simp⟩
  left_inv := fun ⟨⟨i, a⟩, hi⟩ => by
    fin_cases i
    · simp at hi
    · rfl
    · rfl
  right_inv := fun ⟨i, a⟩ => by fin_cases i <;> rfl

private lemma entropy_BC (α : ℝ) :
    BosonicGaussianRenyiViolation.entropy α
      (BosonicGaussianRenyiViolation.restrictModes witnessV (({1} : Finset (Fin 3)) ∪ {2}))
      (BosonicGaussianRenyiViolation.restrictModes
        (BosonicGaussianRenyiViolation.symplecticForm 3) (({1} : Finset (Fin 3)) ∪ {2})) =
    2 * BosonicGaussianRenyiViolation.modeEntropy α 2 := by
  have hchar := block_charpoly_eq Q2 P2 (({1} : Finset (Fin 3)) ∪ {2}) eBC
    (fun u v => by
      rcases u with ⟨⟨i, a⟩, hi⟩
      rcases v with ⟨⟨j, b⟩, hj⟩
      change BosonicGaussianRenyiViolation.restrictModes witnessV _ ⟨(i, a), hi⟩ ⟨(j, b), hj⟩ =
        if a = 0 ∧ b = 0 then Q2 (if i = 1 then 0 else 1) (if j = 1 then 0 else 1)
        else if a = 1 ∧ b = 1 then P2 (if i = 1 then 0 else 1) (if j = 1 then 0 else 1)
        else 0
      fin_cases i
      · simp at hi
      · fin_cases j
        · simp at hj
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP]
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP]
      · fin_cases j
        · simp at hj
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP]
        · fin_cases a <;> fin_cases b <;>
            simp [Q2, P2, BosonicGaussianRenyiViolation.restrictModes, witnessV, witnessQ, witnessP])
    (fun u v => by
      rcases u with ⟨⟨i, a⟩, hi⟩
      rcases v with ⟨⟨j, b⟩, hj⟩
      change BosonicGaussianRenyiViolation.restrictModes
          (BosonicGaussianRenyiViolation.symplecticForm 3) _ ⟨(i, a), hi⟩ ⟨(j, b), hj⟩ =
        BosonicGaussianRenyiViolation.symplecticForm 2 (if i = 1 then 0 else 1, a) (if j = 1 then 0 else 1, b)
      fin_cases i
      · simp at hi
      · fin_cases j
        · simp at hj
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm]
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm]
      · fin_cases j
        · simp at hj
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm]
        · fin_cases a <;> fin_cases b <;>
            simp [BosonicGaussianRenyiViolation.restrictModes, BosonicGaussianRenyiViolation.symplecticForm])
  let μBC : {p : Fin 3 × Fin 2 // p.1 ∈ (({1} : Finset (Fin 3)) ∪ {2})} → ℝ :=
    fun p => if p.1.2 = 0 then 2 else -2
  have hchar' : ((Complex.I • (BosonicGaussianRenyiViolation.restrictModes
      (BosonicGaussianRenyiViolation.symplecticForm 3) (({1} : Finset (Fin 3)) ∪ {2})).map Complex.ofReal) *
    (BosonicGaussianRenyiViolation.restrictModes witnessV (({1} : Finset (Fin 3)) ∪ {2})).map Complex.ofReal).charpoly =
    Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (μBC j : ℂ)) := by
    rw [hchar, Q2_mul_P2, Matrix.det_fin_two, ← eBC.symm.prod_comp]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.prod_prod_type, Fin.prod_univ_two, eBC, μBC,
      Equiv.coe_fn_symm_mk, ite_true, ite_false, one_ne_zero, zero_ne_one,
      Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_neg,
      map_zero, map_neg, map_ofNat]
    ring
  let _ : PartialOrder ℂ := Complex.partialOrder
  have hpsd : ((BosonicGaussianRenyiViolation.restrictModes witnessV (({1} : Finset (Fin 3)) ∪ {2})).map Complex.ofReal).PosSemidef :=
    witnessV_psd.submatrix _
  rw [entropy_eq_of_charpoly α _ _ hpsd (restrict_skew _) μBC hchar',
    ← eBC.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eBC, μBC,
    Equiv.coe_fn_symm_mk, ite_true, ite_false, one_ne_zero, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma witnessQ_mul_P :
    witnessQ * witnessP =
      !![13, -(6 * Real.sqrt 3), 12;
         6 * Real.sqrt 3, -8, 6 * Real.sqrt 3;
         12, -(6 * Real.sqrt 3), 13] := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [witnessQ, witnessP, Matrix.mul_apply, Fin.sum_univ_three]; nlinarith [hs3])

private def eABC :
    {p : Fin 3 × Fin 2 // p.1 ∈ ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2})} ≃ Fin 3 × Fin 2 where
  toFun p := p.1
  invFun x := ⟨x, by
    rcases x with ⟨k, a⟩
    fin_cases k <;> simp⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun _ => rfl

private lemma entropy_ABC (α : ℝ) (hα : 0 < α) :
    BosonicGaussianRenyiViolation.entropy α
      (BosonicGaussianRenyiViolation.restrictModes witnessV ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2}))
      (BosonicGaussianRenyiViolation.restrictModes
        (BosonicGaussianRenyiViolation.symplecticForm 3) ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2})) =
    BosonicGaussianRenyiViolation.modeEntropy α 4 := by
  have hchar := block_charpoly_eq witnessQ witnessP ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2}) eABC
    (fun u v => by
      rcases u with ⟨⟨i, a⟩, hi⟩
      rcases v with ⟨⟨j, b⟩, hj⟩
      change BosonicGaussianRenyiViolation.restrictModes witnessV _ ⟨(i, a), hi⟩ ⟨(j, b), hj⟩ =
        if a = 0 ∧ b = 0 then witnessQ i j
        else if a = 1 ∧ b = 1 then witnessP i j
        else 0
      fin_cases a <;> fin_cases b <;>
        simp [BosonicGaussianRenyiViolation.restrictModes, witnessV])
    (fun u v => by
      rcases u with ⟨⟨i, a⟩, hi⟩
      rcases v with ⟨⟨j, b⟩, hj⟩
      rfl)
  let μABC : {p : Fin 3 × Fin 2 // p.1 ∈ ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2})} → ℝ :=
    fun p => if p.1.1 = 0 then (if p.1.2 = 0 then 4 else -4)
             else (if p.1.2 = 0 then 1 else -1)
  have hchar' : ((Complex.I • (BosonicGaussianRenyiViolation.restrictModes
      (BosonicGaussianRenyiViolation.symplecticForm 3) ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2})).map Complex.ofReal) *
    (BosonicGaussianRenyiViolation.restrictModes witnessV ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2})).map Complex.ofReal).charpoly =
    Finset.prod Finset.univ (fun j => Polynomial.X - Polynomial.C (μABC j : ℂ)) := by
    rw [hchar, witnessQ_mul_P, Matrix.det_fin_three, ← eABC.symm.prod_comp]
    have hs3 : (Polynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
      rw [sq, ← map_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      simp [Polynomial.C_ofNat]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fintype.prod_prod_type, Fin.prod_univ_three,
      Fin.prod_univ_two, eABC, μABC, Equiv.coe_fn_symm_mk, ite_true, ite_false,
      one_ne_zero, zero_ne_one, Fin.isValue, Fin.reduceEq,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_mul,
      map_one, map_neg, map_mul, map_ofNat]
    ring_nf
    rw [hs3]
    ring
  let _ : PartialOrder ℂ := Complex.partialOrder
  have hpsd : ((BosonicGaussianRenyiViolation.restrictModes witnessV ((({0} : Finset (Fin 3)) ∪ {1}) ∪ {2})).map Complex.ofReal).PosSemidef :=
    witnessV_psd.submatrix _
  rw [entropy_eq_of_charpoly α _ _ hpsd (restrict_skew _) μABC hchar',
    ← eABC.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, eABC, μABC,
    Equiv.coe_fn_symm_mk, ite_true, ite_false, one_ne_zero, Fin.isValue, Fin.reduceEq,
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 1),
    modeEntropy_one α hα]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro α hα
  refine ⟨3, witnessV, {0}, {1}, {2}, witness_physical,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  dsimp only
  rw [entropy_B α, entropy_AB α, entropy_BC α, entropy_ABC α (by linarith)]
  have h := scalar_ineq α hα
  linarith
