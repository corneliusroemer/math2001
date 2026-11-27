.. _sqrt_two:

The square root of two
----------------------

.. admonition:: Theorem

   There do not exist natural numbers :math:`a` and :math:`b` with :math:`b\ne 0`, for which
   :math:`a^2=2b^2`.

This is another theorem which dates back to the ancient Greeks, in this case to the
`followers of Pythagoras <https://en.wikipedia.org/wiki/Square_root_of_2>`_, c. 450 BC.

This theorem constitutes most of the work of proving that the square root of two is *irrational*,
that is, not a rational number (:math:`\mathbb{Q}`). We can't draw that conclusion here since we
haven't yet defined rational numbers precisely, but we will circle back to it later in the book.

.. admonition:: Proof

   We will show a logically equivalent fact: that for all natural numbers :math:`a` and :math:`b`
   with :math:`b\ne 0`, it holds that :math:`a^2\ne 2b^2`.  We prove this by strong induction on
   :math:`b`.

   Let :math:`a` and :math:`b` be natural numbers and suppose that for all natural numbers
   :math:`r`, :math:`s` with :math:`s<b` and :math:`s\ne 0`, it holds that :math:`r^2\ne 2s^2`.

   Suppose that :math:`a^2= 2b^2`.  Then :math:`a^2` is even, so by one of the exercises to
   :numref:`Section %s <induction_intro>`, :math:`a` is even.  Let :math:`k` be a natural number
   such that :math:`a=2k`.  Then

   .. math::

      2 b ^ 2 &= a ^ 2\\
        &= (2 k) ^ 2 \\
        & = 2 (2 k ^ 2),

   so :math:`b^2=2k^2`.  Then

   .. math::

      0 &< b^2\\
      &=2k^2\\
      &=k(2k),

   so :math:`k>0`, so :math:`k\ne 0`.

   We therefore invoke the inductive hypothesis with :math:`r=b`, :math:`s=k`.  (Note that

   .. math::

      k^2&< k^2+k^2\\
        &=2k^2\\
        &=b^2,

   so :math:`k<b`, so the induction is well-founded.)  The inductive hypothesis gives that
   :math:`b^2\ne 2k^2`, contradiction.  So it cannot be that :math:`a^2\ne 2b^2`.

In Lean we break this argument into three pieces.   The lemma ``irrat_aux_wf`` is the
justification for the well-foundedness of the strong induction.  Like in
:numref:`Example %s <euclidean_algorithm_def>`, we tag the well-foundedness lemma with
``@[decreasing]`` to make it available later for the strong induction.

.. code-block:: lean

   @[decreasing] theorem irrat_aux_wf (b k : ℕ) (hk : k ≠ 0) (hbk : b ^ 2 = 2 * k ^ 2) :
       k < b := by
     have h :=
     calc k ^ 2 < k ^ 2 + k ^ 2 := by extra
       _ = 2 * k ^ 2 := by ring
       _ = b ^ 2 := by rw [hbk]
     cancel 2 at h

The lemma ``irrat_aux`` is the claim which is proved by strong induction.  It contains the central
argument of the proof.  In Lean, the exercise to :numref:`Section %s <induction_intro>` which is used
in this step has the name ``Nat.even_of_pow_even``.

.. code-block:: lean

   theorem irrat_aux (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
     intro hab
     have H : Nat.Even a
     · apply Nat.even_of_pow_even (n := 2)
       use b ^ 2
       apply hab
     obtain ⟨k, hk⟩ := H
     have hbk :=
       calc 2 * b ^ 2 = a ^ 2 := by rw [hab]
         _ = (2 * k) ^ 2 := by rw [hk]
         _ = 2 * (2 * k ^ 2) := by ring
     cancel 2 at hbk
     have hk' :=
       calc 0 < b ^ 2 := by extra
         _ = 2 * k ^ 2 := by rw [hbk]
         _ = k * (2 * k) := by ring
     cancel 2 * k at hk'
     have hk'' : k ≠ 0 := ne_of_gt hk'
     have IH := irrat_aux b k -- inductive hypothesis
     have : b ^ 2 ≠ 2 * k ^ 2 := IH hk''
     contradiction
   termination_by _ => b

Finally, the main theorem is actually logically equivalent to ``irrat_aux``, and its proof consists
of establishing this logical equivalence.

.. code-block:: lean

   example : ¬ ∃ a b : ℕ, b ≠ 0 ∧ a ^ 2 = 2 * b ^ 2 := by
     intro h
     obtain ⟨a, b, hb, hab⟩ := h
     have := irrat_aux a b hb
     contradiction

That was fun ... let's do it again!  Here is a different proof of the same theorem.  Or, *nearly*
the same theorem -- this proof works better for integers.  (It would be fiddly but not fundamentally
difficult to convert the integer version to the natural number version or vice versa, using the
techniques from :numref:`Section %s <euclid_lemma>`.)

.. admonition:: Theorem

   There do not exist integers :math:`a` and :math:`b` with :math:`b\ne 0`, for which
   :math:`a^2=2b^2`.

.. admonition:: Proof

   Suppose that :math:`a` and :math:`b` were integers with :math:`b\ne 0` and :math:`a^2=2b^2`.

   Denote by :math:`d` the greatest common divisor of :math:`a` and :math:`b`.
   By :numref:`Example %s <common_divisor>`, :math:`d\mid a` and
   :math:`d\mid b`.  Let :math:`k` and :math:`l` be integers such that
   :math:`a=dk` and :math:`b=dl`.

   Also by :numref:`Example %s <bezout_gcd>` (Bézout's identity) there exist integers :math:`x` and
   :math:`y` such that :math:`xa+yb=d`.

   The key calculation is the following  (:math:`\dagger`).:

   .. math::

      (2k y + lx) ^ 2 \cdot d^2
        &= (2(dk) y + (d l) x) ^ 2 \\
        &= (2 a y + b x) ^ 2 \\
        &= 2  (x a + y b) ^ 2 + (x ^ 2 - 2  y ^ 2) (b ^ 2 - 2  a ^ 2) \\
        &= 2  d ^ 2 + (x ^ 2 - 2  y ^ 2)  (b ^ 2 - b ^ 2) \\
        &= 2 \cdot d^2 \\

   We have that :math:`d\ne 0`, since if not,

   .. math::

      b &=dl\\
      &=0\cdot l\\
      &=0,

   contradiction.  Hence by (:math:`\dagger`),

   .. math::

      (2k y + lx) ^ 2 = 2.

   But by :numref:`Example %s <int_sq_ne_two>`, no integer squares to 2, so this is impossible.

Note the use of Brahmagupta's identity (:numref:`Example %s <1_1_3>`) above in the middle of the key
calculation.

.. code-block:: lean

   example : ¬ ∃ a b : ℤ, b ≠ 0 ∧ b ^ 2 = 2 * a ^ 2 := by
     intro h
     obtain ⟨a, b, hb, hab⟩ := h
     have Ha : gcd a b ∣ a := gcd_dvd_left a b
     have Hb : gcd a b ∣ b := gcd_dvd_right a b
     obtain ⟨k, hk⟩ := Ha
     obtain ⟨l, hl⟩ := Hb
     obtain ⟨x, y, h⟩ := bezout a b
     set d := gcd a b
     have key :=
     calc (2 * k * y + l * x) ^ 2 * d ^ 2
         = (2 * (d * k) * y + (d * l) * x) ^ 2 := by ring
       _ = (2 * a * y + b * x) ^ 2 := by rw [hk, hl]
       _ = 2 * (x * a + y * b) ^ 2 + (x ^ 2 - 2 * y ^ 2) * (b ^ 2 - 2 * a ^ 2) := by ring
       _ = 2 * d ^ 2 + (x ^ 2 - 2 * y ^ 2) * (b ^ 2 - b ^ 2) := by rw [h, hab]
       _ = 2 * d ^ 2 := by ring
     have hd : d ≠ 0
     · intro hd
       have :=
       calc b = d * l := hl
         _ = 0 * l := by rw [hd]
         _ = 0 := by ring
       contradiction
     cancel d ^ 2 at key
     have := sq_ne_two (2 * k * y + l * x)
     contradiction
