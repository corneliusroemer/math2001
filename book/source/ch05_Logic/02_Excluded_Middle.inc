.. _lem:

The law of the excluded middle
------------------------------

A tradition which `goes back <https://en.wikipedia.org/wiki/Perfect_number>`_ to the
`ancient Greeks <https://en.wikipedia.org/wiki/Amicable_numbers>`_
is to give a slightly silly name to a class of numbers, in order to provide shorter theorem
statements while studying it.  In that vein, I present, just for this section ... the superpowered
numbers!

.. admonition:: Definition

   A natural number :math:`k` is *superpowered*, if for every natural number :math:`n`, the number
   :math:`k^{k^n} + 1` is prime.

.. code-block:: lean

   def Superpowered (k : ℕ) : Prop := ∀ n : ℕ, Prime (k ^ k ^ n + 1)

Example
~~~~~~~

Is 0 superpowered?  :math:`0^{0^0}+1=1`, :math:`0^{0^1}+1=2`, :math:`0^{0^2}+1=2`,
:math:`0^{0^3}+1=2`.  We can also do these calculations in Lean:

.. code-block:: lean

   #eval 0 ^ 0 ^ 0 + 1 -- 1
   #eval 0 ^ 0 ^ 1 + 1 -- 2
   #eval 0 ^ 0 ^ 2 + 1 -- 2

The first is not prime, the others are, but taking them together, the "for all" in the definition is
false.  Formally:

.. admonition:: Lemma

   0 is not superpowered.

.. admonition:: Proof

   Suppose 0 were superpowered.  Then in particular :math:`0^{0^0}+1=1` would be prime, which is a
   contradiction, since 1 is not prime.

To write this in Lean, we use the lemma ``not_prime_one``, from an exercise to
:numref:`Section %s <contradiction>`.

.. code-block:: lean

   theorem not_superpowered_zero : ¬ Superpowered 0 := by
     intro h
     have one_prime : Prime (0 ^ 0 ^ 0 + 1) := h 0
     conv at one_prime => numbers -- simplifies that statement to `Prime 1`
     have : ¬ Prime 1 := not_prime_one
     contradiction

Don't worry too much about the unfamiliar tactic ``conv`` in the above proof -- we will not
encounter it outside of this section.  Just compare the goal state before and after the use of the
tactic and check that you agree intuitively with the transformation which occurred.

Example
~~~~~~~

Is 1 superpowered?

.. code-block:: lean

   #eval 1 ^ 1 ^ 0 + 1 -- 2
   #eval 1 ^ 1 ^ 1 + 1 -- 2
   #eval 1 ^ 1 ^ 2 + 1 -- 2

.. admonition:: Lemma

   1 is superpowered.

.. admonition:: Proof

   Let :math:`n` be a natural number.  Then :math:`1^{1^n}+1=1^1+1=2`, which is prime.

To write this in Lean, we use the lemma ``prime_two``, from :numref:`Example %s <prime_def>`.

.. code-block:: lean

   theorem superpowered_one : Superpowered 1 := by
     intro n
     conv => ring -- simplifies goal from `Prime (1 ^ 1 ^ n + 1)` to `Prime 2`
     apply prime_two

Example
~~~~~~~

Is 2 superpowered?

.. code-block:: lean

   #eval 2 ^ 2 ^ 0 + 1 -- 3
   #eval 2 ^ 2 ^ 1 + 1 -- 5
   #eval 2 ^ 2 ^ 2 + 1 -- 17
   #eval 2 ^ 2 ^ 3 + 1 -- 257
   #eval 2 ^ 2 ^ 4 + 1 -- 65537

All these numbers are prime, as it happens.  But checking 257 is prime using our usual lemma
``better_prime_test`` will be a good 30 lines of calculations in Lean, and as for 65537, I
certainly don't have the patience.  The next one will be even worse.  Let's leave the question of
2 open for now.

Example
~~~~~~~

Is 3 superpowered?

.. code-block:: lean

   #eval 3 ^ 3 ^ 0 + 1 -- 4
   #eval 3 ^ 3 ^ 1 + 1 -- 28
   #eval 3 ^ 3 ^ 2 + 1 -- 19684

Nope!  It fails even at the first step.

.. admonition:: Lemma

   3 is not superpowered.

.. admonition:: Proof

   Suppose 3 were superpowered.  Then in particular :math:`3^{3^0}+1=4` would be prime, which is a
   contradiction, since :math:`4=2\cdot 2`.

Remember to use the lemma ``not_prime`` in Lean to prove that a number is not prime by producing a
factor for it.

.. code-block:: lean

   theorem not_superpowered_three : ¬ Superpowered 3 := by
     intro h
     dsimp [Superpowered] at h
     have four_prime : Prime (3 ^ 3 ^ 0 + 1) := h 0
     conv at four_prime => numbers -- simplifies that statement to `Prime 4`
     have four_not_prime : ¬ Prime 4
     · apply not_prime 2 2
       · numbers -- show `2 ≠ 1`
       · numbers -- show `2 ≠ 4`
       · numbers -- show `4 = 2 * 2`
     contradiction

.. _lem_problem:

Example
~~~~~~~

All this was warmup.  Here is the question I really want to study.

.. admonition:: Problem

   Prove that there exists a natural number :math:`k`, such that :math:`k` is superpowered and
   :math:`k+1` is not.

.. admonition:: Solution

   We consider two cases, depending on whether or not 2 is superpowered.

   If 2 is superpowered, then :math:`k=2` has the desired property, since 2 is superpowered and 3
   is not superpowered.

   If not, then :math:`k=1` has the desired property, since 1 is superpowered and 2 is not
   superpowered. [#]_

The point about this proof is that it works even though we don't know whether 2 is superpowered or
not.  Either way, we have a way of solving the problem.

The fact that any statement (such as "2 is superpowered") must be either true or false is an axiom
of mathematics, called the *law of the excluded middle*.  Therefore, this is always a valid case
division in a proof, although it is relatively rare to need to do it.

In Lean, you can perform a case division on the truth or falsehood of a statement by using the
tactic ``by_cases``.  In the proof that follows, using this tactic takes us from a goal state of

.. code-block:: text

   ⊢ ∃ k, Superpowered k ∧ ¬ Superpowered (k + 1)

to a goal state with two goals, one under the assumption ``Superpowered 2`` and one under the
assumption ``¬ Superpowered 2``.

.. code-block:: text

   h2 : Superpowered 2
   ⊢ ∃ k, Superpowered k ∧ ¬ Superpowered (k + 1)

   h2 : ¬ Superpowered 2
   ⊢ ∃ k, Superpowered k ∧ ¬ Superpowered (k + 1)

Here is the full proof in Lean.

.. code-block:: lean

   example : ∃ k : ℕ, Superpowered k ∧ ¬ Superpowered (k + 1) := by
     by_cases h2 : Superpowered 2
     · use 2
       constructor
       · apply h2
       · apply not_superpowered_three
     · use 1
       constructor
       · apply superpowered_one
       · apply h2

Example
~~~~~~~

As noted above, it's relatively rare to need to use the law of the excluded middle in a proof.  But
here is one more example where it's needed, this time from propositional logic: "two wrongs make a
right".

.. code-block:: lean

   example {P : Prop} (hP : ¬¬P) : P := by
     by_cases hP : P
     · apply hP
     · contradiction

Exercises
~~~~~~~~~

1. Let us call a real number :math:`x` *tribalanced*, if for every natural number :math:`n`, the
   inequality :math:`\left(1+\frac{x}{n}\right)^n<3` holds.  Show that there exists a real number
   :math:`x`, such that :math:`x` is tribalanced and :math:`x+1` is not.

   .. code-block:: lean

      def Tribalanced (x : ℝ) : Prop := ∀ n : ℕ, (1 + x / n) ^ n < 3

      example : ∃ x : ℝ, Tribalanced x ∧ ¬ Tribalanced (x + 1) := by
        sorry

2. Prove that :math:`\lnot P \to \lnot Q` is logically equivalent to :math:`Q \to P`.  You will
   need to use the law of the excluded middle.

   This logical equivalence is known as the *principle of contraposition*.  You might like to
   compare their truth tables as a sanity check.

   .. code-block:: lean

      example (P Q : Prop) : (¬P → ¬Q) ↔ (Q → P) := by
        sorry

3. In case you're still wondering:  2 is not superpowered.  The question was raised in 1650 by the
   mathematician Pierre de Fermat, who observed, as we did, that 3, 5, 17, 257 and 65537 are all
   prime. It was settled in 1732, when Leonhard Euler showed that the next number in the sequence,
   :math:`2^{2^5}+1=4294967297`, is equal to :math:`641 \times 6700417` and therefore not prime.

   Use Euler's discovery to give a proof without case division to the problem in
   :numref:`Example %s <lem_problem>`.

   .. code-block:: lean

      example : ∃ k : ℕ, Superpowered k ∧ ¬ Superpowered (k + 1) := by
        sorry

.. rubric:: Footnotes

.. [#] Experts will notice that this proof adapts the idea from a more famous
   problem: show that there exists an irrational power of an irrational number which is rational.
