.. _strong_induction:

Strong induction
----------------

Example
~~~~~~~

We have been encountering increasingly complicated induction principles, starting from "simple
induction" in :numref:`Example %s <first_induction_example>` and eventually reaching rather niche
induction principles like "two-step induction from a specified starting point" in
:numref:`Example %s <two_step_starting_point>`.  Rather than develop more and more exotic induction
principles as our problems become yet more complicated, let's explain a more general method: *strong
induction*.  This method lets us prove a proposition for the natural numbers one by one, relying at
each step not just on the immediately previous step, but on *any* previous step.

Let's re-do :numref:`Example %s <fibonacci>` using strong induction.  The differences
will be more apparent in Lean, but we start with a text proof, where the difference amounts to a
change of emphasis.

.. admonition:: Problem

   Show that for all natural numbers :math:`n`, :math:`F_n \le 2^n`.

.. admonition:: Solution

   We prove this by strong induction on :math:`n`. Let :math:`n` be a natural number and suppose that
   for all natural numbers :math:`m < n`, :math:`F_m \le 2^m`. :math:`(\star)`

   We consider cases according to whether :math:`n` is 0, 1, or :math:`k + 2` for some
   natural number :math:`k`.

   For :math:`n=0`, we have that

   .. math::

      F_0&=1\\
      &\le 2^0.

   For :math:`n=1`, we have that

   .. math::

      F_1&=1\\
      &\le 2^1.

   For :math:`n=k+2`, we have that :math:`k<k+2` and :math:`k+1<k+2`, so by the inductive hypothesis
   :math:`(\star)`, :math:`F_k\le 2^k` and :math:`F_{k+1}\le 2^{k+1}`.  Thus

   .. math::

      F_{k+2}&=F_{k+1}+F_k\\
      &\le 2^{k+1}+2^k\\
      &\le 2^{k+1}+2^k+2^k\\
      &= 2^{k+1}+2^{k+1}\\
      &= 2^{k+2}.

In Lean, strong induction can be used in a proof almost silently.  We set up a theorem
stating the result we want to prove by strong induction (here the statement

   for all natural numbers :math:`n`, :math:`F_n \le 2^n`

which I have named ``F_bound`` in Lean).  Then within the proof of that theorem we can refer to the
theorem itself!  Lean will attempt to check for us that we are using the theorem only for input
values smaller than the value currently being studied.

You might find this suspicious, or in danger of becoming circular.  Check for yourself that if you
try to invoke the lemma ``F_bound`` at the value :math:`n` itself, or at a larger value like
:math:`n + 17`, then Lean gives an error.

.. code-block:: lean

   theorem F_bound (n : ℕ) : F n ≤ 2 ^ n := by
     match n with
     | 0 =>
         calc F 0 = 1 := by rw [F]
           _ ≤ 2 ^ 0 := by numbers
     | 1 =>
         calc F 1 = 1 := by rw [F]
           _ ≤ 2 ^ 1 := by numbers
     | k + 2  =>
         have IH1 := F_bound k -- first inductive hypothesis
         have IH2 := F_bound (k + 1) -- second inductive hypothesis
         calc F (k + 2) = F (k + 1) + F k := by rw [F]
           _ ≤ 2 ^ (k + 1) + 2 ^ k := by rel [IH1, IH2]
           _ ≤ 2 ^ (k + 1) + 2 ^ k + 2 ^ k := by extra
           _ = 2 ^ (k + 2) := by ring

.. _exists_prime_factor:

Example
~~~~~~~

.. admonition:: Theorem

   Let :math:`n \geq 2` be a natural number.  Then there exists a prime number :math:`p` which is a
   factor of :math:`n`.

.. admonition:: Proof

   We prove this by strong induction on :math:`n`. Let :math:`n` be a natural number and suppose that
   for all natural numbers :math:`2 \le m < n`, there exists a prime number :math:`p` which is a
   factor of :math:`m`. :math:`(\star)`

   If :math:`n` is prime, then :math:`n` itself is a prime factor of :math:`n`, and we are done.

   If :math:`n` is not prime, then since :math:`n \geq 2`, there exists a natural number
   :math:`2 \le m < n` which is a factor of :math:`n`.  (This was proved in one of the exercises in
   :numref:`Section %s <negation_normalize>`.)  By the inductive hypothesis :math:`(\star)`, there
   exists a prime number :math:`p` which is a factor of :math:`m`.

   Since :math:`m\mid n`, there exists a natural number :math:`x` such that :math:`n = mx`.  Since
   :math:`p \mid m`, there exists a natural number :math:`y` such that :math:`m = py`. Then

   .. math::

      n &=mx\\
      &=(py)x\\
      &=p(xy),

   so :math:`p` is a factor of :math:`n` too.

Here is the same proof in Lean.  The lemma from the exercise in
:numref:`Section %s <negation_normalize>` has the Lean name ``exists_factor_of_not_prime``.

Notice that this is again a strong induction proof: we are invoking the theorem (which we name
``exists_prime_factor``), instantiated for :math:`m`, within the proof of the theorem instantiated
for :math:`n`.  At that point Lean has a hypothesis available saying that :math:`m<n`, so this is
valid.

.. code-block:: lean

   theorem exists_prime_factor {n : ℕ} (hn2 : 2 ≤ n) : ∃ p : ℕ, Prime p ∧ p ∣ n := by
     by_cases hn : Prime n
     · -- case 1: `n` is prime
       use n
       constructor
       · apply hn
       · use 1
         ring
     · -- case 2: `n` is not prime
       obtain ⟨m, hm2, _, ⟨x, hx⟩⟩ := exists_factor_of_not_prime hn hn2
       have IH : ∃ p, Prime p ∧ p ∣ m := exists_prime_factor hm2 -- inductive hypothesis
       obtain ⟨p, hp, y, hy⟩ := IH
       use p
       constructor
       · apply hp
       · use x * y
         calc n = m * x := hx
           _ = (p * y) * x := by rw [hy]
           _ = p * (x * y) := by ring

Exercises
~~~~~~~~~

1. Show that for all natural numbers :math:`n>0`, there exist natural numbers :math:`a` and
   :math:`x`, with :math:`x` odd, such that :math:`n=2^ax`.

   Suggested approach: start with a case split on the parity of :math:`n`, using the lemma
   ``even_or_odd``.

   .. code-block:: lean

      theorem extract_pow_two (n : ℕ) (hn : 0 < n) : ∃ a x, Odd x ∧ n = 2 ^ a * x := by
        sorry
