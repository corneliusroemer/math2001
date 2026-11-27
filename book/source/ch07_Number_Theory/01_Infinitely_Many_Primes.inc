.. _infinitude_primes:

Infinitely many primes
----------------------

.. admonition:: Theorem

   There are infinitely many prime numbers.

This is a an `extremely old <https://en.wikipedia.org/wiki/Euclid%27s_theorem>`_ theorem, with the
first known proof written in Euclid's *Elements* in about 300 BC.

.. admonition:: Proof

   We show that for a given natural number :math:`N`, there exists a prime number :math:`p \geq N`.

   Consider :math:`N!`, the factorial of :math:`N`.  By one of the exercises to
   :numref:`Section %s <recurrences>`, :math:`0<N!`, so :math:`2 \le N! + 1`. Therefore, by
   :numref:`Example %s <exists_prime_factor>`, there exists a prime number :math:`p` which is a
   factor of :math:`N! + 1`.

   Let :math:`k` be a natural number such that :math:`N! + 1=pk`. This number :math:`k` cannot be
   zero, since if it were, we would have

   .. math::

      0&< N! + 1\\
      &=p \cdot 0\\
      &=0,

   contradiction.  Thus :math:`k>0`, so :math:`k` is of the form :math:`l+1` for some natural number
   :math:`l`, and :math:`N! + 1=p(l+1)`.

   We now show that :math:`p` is not a factor of :math:`N!`, by showing that :math:`N!` lies between
   the consecutive multiples :math:`pl` and :math:`p(l+1)` of :math:`p`.  (This is the test from
   :numref:`Example %s <not_divisible_proof>`.) Indeed,

   .. math::

      pl+p&=p(l+1)\\
      &=N!+1\\
      &< N!+p,

   so :math:`pl< N!`, and

   .. math::

      N!&< N!+1\\
      &=p(l+1).

   If :math:`p\le N`, then by :numref:`Example %s <factorial>`, :math:`p` would be a factor of
   :math:`N!`, which contradicts what we just proved.  Therefore  :math:`p > N`. This gives the
   required prime number greater than or equal to :math:`N`.

In Lean, the exercise to :numref:`Section %s <recurrences>` has the name ``factorial_pos``,
:numref:`Example %s <exists_prime_factor>` has the name ``exists_prime_factor``,
:numref:`Example %s <not_divisible_proof>` has the name ``Nat.not_dvd_of_exists_lt_and_lt``, and
:numref:`Example %s <factorial>` has the name ``dvd_factorial``.

.. code-block:: lean

   example (N : ℕ) : ∃ p ≥ N, Prime p := by
     have hN0 : 0 < N ! := by apply factorial_pos
     have hN2 : 2 ≤ N ! + 1 := by addarith [hN0]
     -- `N! + 1` has a prime factor, `p`
     obtain ⟨p, hp, hpN⟩ : ∃ p : ℕ, Prime p ∧ p ∣ N ! + 1 := exists_prime_factor hN2
     have hp2 : 2 ≤ p
     · obtain ⟨hp', hp''⟩ := hp
       apply hp'
     obtain ⟨k, hk⟩ := hpN
     match k with
     | 0 => -- if `k` is zero, contradiction
       have k_contra :=
       calc 0 < N ! + 1 := by extra
         _ = p * 0 := hk
         _ = 0 := by ring
       numbers at k_contra
     | l + 1 => -- so `k = l + 1` for some `l`
       -- the key fact: `p` is not a factor of `N!`
       have key : ¬ p ∣ (N !)
       · apply Nat.not_dvd_of_exists_lt_and_lt (N !)
         use l
         constructor
         · have :=
           calc p * l + p = p * (l + 1) := by ring
             _ = N ! + 1 := by rw [hk]
             _ < N ! + p := by addarith [hp2]
           addarith [this]
         · calc N ! < N ! + 1 := by extra
             _ = p * (l + 1) := by rw [hk]
       -- so `p` is a prime number greater than or equal to `N`, as we sought
       use p
       constructor
       · obtain h_le | h_gt : p ≤ N ∨ N < p := le_or_lt p N
         · have : p ∣ (N !)
           · apply dvd_factorial
             · extra
             · addarith [h_le]
           contradiction
         · addarith [h_gt]
       · apply hp
